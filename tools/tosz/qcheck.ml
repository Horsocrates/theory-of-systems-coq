(* qcheck.ml — the quantization checker of step K4 as a separate program (step C5).

     node tools/quantization-trial/check-quantization.cjs <task.json> --emit <task.txt>
     qcheck <task.txt>

   check-quantization.cjs asks the Rocq kernel to evaluate the checkers; with --emit it only
   writes the task in a plain text form.  This program reads that form and runs the same
   definitions extracted to OCaml (module Tos_codec): net_bound and half_steps (the bound B,
   theorem quantized_net_bound), max_deviation, certified_points and certified_boxes (theorems
   certify_point_sound, certify_sound), agreeing_points, correct_points, quantize_net, points_ok
   and ltb_Q.  Numbers stay exact: Z and Q of the proofs, no floating point in the verdicts.  It
   prints the same lines as check-quantization.cjs; only the line about the time differs.

   Not proved (this file): the reading of the text form and the printing of the answers.  The
   decimal approximation in brackets is printed through a floating-point number, as in
   check-quantization.cjs; the exact fraction stands before it.

   The text form (one record per line, numbers "p/q" or integers):
     qcheck-task 1
     task <the path of the JSON task, as given>
     dim <n>
     classes <c>
     layers <L>
     layer <neurons>                       then, for each neuron:
     neuron <k> <w1> .. <wk> <b>
     steps <L> <s1> .. <sL>
     R <r>
     points <m>                            then m lines:  point <n> <x1> .. <xn>
     boxes <b> | boxes none                then b lines:  box <n> <lo1> <hi1> .. <lon> <hin>
     labels <m> <y1> .. <ym> | labels none
     end *)

open Tos_codec

exception Fail of string

let fail fmt = Printf.ksprintf (fun s -> raise (Fail s)) fmt

let nat_of_int n =
  if n < 0 then fail "отрицательное натуральное";
  let rec go acc k = if k = 0 then acc else go (S acc) (k - 1) in
  go O n

let int_of_nat n =
  let rec go acc = function O -> acc | S m -> go (acc + 1) m in
  go 0 n

let rec pos_of_int n =
  if n <= 1 then XH else if n land 1 = 0 then XO (pos_of_int (n lsr 1)) else XI (pos_of_int (n lsr 1))

let z_of_int n = if n = 0 then Z0 else if n > 0 then Zpos (pos_of_int n) else Zneg (pos_of_int (-n))
let z_ten = z_of_int 10
let q_zero : q = { qnum = Z0; qden = XH }

let is_digit c = c >= '0' && c <= '9'

let z_of_digits s =
  String.fold_left (fun acc c -> Z.add (Z.mul acc z_ten) (z_of_int (Char.code c - 48))) Z0 s

let parse_z s =
  let n = String.length s in
  let neg, i0 = if n > 0 && s.[0] = '-' then (true, 1) else if n > 0 && s.[0] = '+' then (false, 1) else (false, 0) in
  let ds = String.sub s i0 (n - i0) in
  if ds = "" || not (String.for_all is_digit ds) then fail "не целое число: %S" s;
  let z = z_of_digits ds in
  if neg then Z.sub Z0 z else z

(* "p/q" or "p" as the rational p # q, as the JSON task names it (not reduced) *)
let parse_q s : q =
  match String.index_opt s '/' with
  | None -> { qnum = parse_z s; qden = XH }
  | Some k ->
      let p = parse_z (String.sub s 0 k) and d = parse_z (String.sub s (k + 1) (String.length s - k - 1)) in
      (match d with Zpos d -> { qnum = p; qden = d } | _ -> fail "знаменатель не положителен: %S" s)

let parse_int s =
  if s = "" || not (String.for_all is_digit s) then fail "не натуральное число: %S" s;
  if String.length s > 15 then fail "слишком большое число: %S" s;
  int_of_string s

(* exact printing *)
let string_of_z z =
  let neg, a = match z with Zneg p -> (true, Zpos p) | _ -> (false, z) in
  if a = Z0 then "0"
  else begin
    let rec go a acc =
      if a = Z0 then acc
      else
        let r = Z.modulo a z_ten in
        let d = match r with Z0 -> 0 | Zpos p -> (let rec v = function XH -> 1 | XO p -> 2 * v p | XI p -> 2 * v p + 1 in v p) | Zneg _ -> 0 in
        go (Z.div a z_ten) (Char.chr (48 + d) :: acc) in
    (if neg then "-" else "") ^ String.of_seq (List.to_seq (go a []))
  end

let shown (x : q) = if x.qden = XH then string_of_z x.qnum else string_of_z x.qnum ^ "/" ^ string_of_z (Zpos x.qden)

(* the decimal approximation, as check-quantization.cjs prints it (toPrecision(6) of JavaScript) *)
let rec float_of_pos = function XH -> 1.0 | XO p -> 2.0 *. float_of_pos p | XI p -> 2.0 *. float_of_pos p +. 1.0
let float_of_z = function Z0 -> 0.0 | Zpos p -> float_of_pos p | Zneg p -> -. float_of_pos p

let to_precision6 x =
  if x = 0.0 then "0.00000"
  else begin
    let s = Printf.sprintf "%.5e" x in
    let i = String.index s 'e' in
    let es = String.sub s (i + 1) (String.length s - i - 1) in
    let eneg = String.length es > 0 && es.[0] = '-' in
    let digits = if String.length es > 0 && (es.[0] = '-' || es.[0] = '+') then String.sub es 1 (String.length es - 1) else es in
    let e = (if eneg then -1 else 1) * int_of_string digits in
    if e < -6 || e >= 6 then String.sub s 0 i ^ "e" ^ (if e >= 0 then "+" else "-") ^ string_of_int (abs e)
    else Printf.sprintf "%.*f" (5 - e) x
  end

let decimal (x : q) = to_precision6 (float_of_z x.qnum /. float_of_pos x.qden)

(* ------------------------------------------------------------------------------------------ *)
(* Reading the text form                                                                       *)
(* ------------------------------------------------------------------------------------------ *)

let read_task path =
  let raw = try In_channel.with_open_bin path In_channel.input_all with Sys_error e -> fail "не читается %s (%s)" path e in
  let lines = List.map (fun l -> let n = String.length l in if n > 0 && l.[n - 1] = '\r' then String.sub l 0 (n - 1) else l)
      (String.split_on_char '\n' raw) in
  let lines = Array.of_list (List.filter (fun l -> String.trim l <> "") lines) in
  let pos = ref 0 in
  let next_line () =
    if !pos >= Array.length lines then fail "файл задачи оборвался";
    let l = lines.(!pos) in incr pos; l in
  let tokens l = List.filter (fun t -> t <> "") (String.split_on_char ' ' l) in
  let expect key =
    match tokens (next_line ()) with
    | k :: rest when k = key -> rest
    | _ -> fail "ожидалась запись %S (строка %d)" key !pos in
  (match expect "qcheck-task" with ["1"] -> () | _ -> fail "неизвестная версия файла задачи");
  let task_line = next_line () in
  if String.length task_line < 5 || String.sub task_line 0 5 <> "task " then fail "ожидалась запись \"task\"";
  let task_name = String.sub task_line 5 (String.length task_line - 5) in
  let one key = match expect key with [v] -> v | _ -> fail "запись %S: ожидалось одно значение" key in
  let dim = parse_int (one "dim") in
  let classes = parse_int (one "classes") in
  let nlayers = parse_int (one "layers") in
  let net = List.init nlayers (fun _ ->
      let nn = parse_int (one "layer") in
      List.init nn (fun _ ->
          match expect "neuron" with
          | k :: rest ->
              let k = parse_int k in
              if List.length rest <> k + 1 then fail "нейрон: ожидалось %d весов и смещение" k;
              let qs = List.map parse_q rest in
              (List.filteri (fun i _ -> i < k) qs, List.nth qs k)
          | [] -> fail "пустая запись нейрона")) in
  let steps = match expect "steps" with
    | k :: rest -> if List.length rest <> parse_int k then fail "steps: не то число шагов"; List.map parse_q rest
    | [] -> fail "пустая запись steps" in
  let r = parse_q (one "R") in
  let npts = parse_int (one "points") in
  let points = List.init npts (fun _ ->
      match expect "point" with
      | k :: rest -> if List.length rest <> parse_int k then fail "point: не то число координат"; List.map parse_q rest
      | [] -> fail "пустая запись point") in
  let boxes = match expect "boxes" with
    | ["none"] -> None
    | [b] -> Some (List.init (parse_int b) (fun _ ->
        match expect "box" with
        | k :: rest ->
            let k = parse_int k in
            if List.length rest <> 2 * k then fail "box: не то число границ";
            let qs = Array.of_list (List.map parse_q rest) in
            List.init k (fun j -> (qs.(2 * j), qs.(2 * j + 1)))
        | [] -> fail "пустая запись box"))
    | _ -> fail "запись boxes" in
  let labels = match expect "labels" with
    | ["none"] -> None
    | k :: rest -> if List.length rest <> parse_int k then fail "labels: не то число меток"; Some (List.map parse_int rest)
    | [] -> fail "пустая запись labels" in
  ignore (expect "end");
  (task_name, dim, classes, net, steps, r, points, boxes, labels)

let () =
  set_binary_mode_out stdout true;
  set_binary_mode_out stderr true;
  match Array.to_list Sys.argv with
  | [_; path] ->
      (try
         let task_name, dim, classes, net, steps, r, points, boxes, labels = read_task path in
         let t0 = Sys.time () in
         let n = nat_of_int dim in
         let prem = [ List.length steps = List.length net;
                      List.for_all (fun s -> ltb_Q q_zero s) steps;
                      qle_bool q_zero r;
                      points_ok r n points ] in
         let b = qred (net_bound (half_steps steps) net n r q_zero) in
         let dev = qred (max_deviation steps net points) in
         let cpts = int_of_nat (certified_points steps net r points) in
         let agree = int_of_nat (agreeing_points steps net points) in
         let cbox = Option.map (fun bx -> int_of_nat (certified_boxes steps net r (nat_of_int classes) bx)) boxes in
         let corr = Option.map (fun ys ->
             if List.length ys <> List.length points then fail "меток %d, точек %d" (List.length ys) (List.length points);
             let labelled = List.combine points (List.map nat_of_int ys) in
             (int_of_nat (correct_points net labelled), int_of_nat (correct_points (quantize_net steps net) labelled))) labels in
         let seconds = Sys.time () -. t0 in
         let np = List.length points in
         print_endline ("задача: " ^ task_name);
         print_endline ("сеть: " ^ String.concat "-" (List.map (fun l -> string_of_int (List.length l)) net)
                        ^ " нейронов по слоям, входов " ^ string_of_int dim ^ "; шаги: "
                        ^ String.concat ", " (List.map shown steps) ^ "; R = " ^ shown r);
         print_endline ("посылки теорем (число шагов = числу слоёв, шаги > 0, R >= 0, точки в коробке и нужной длины): "
                        ^ String.concat ", " (List.map string_of_bool prem));
         if List.exists not prem then
           print_endline "  ВНИМАНИЕ: не все посылки выполнены — теорема о границе к этим данным не применяется.";
         print_endline ("граница B:                          " ^ shown b ^ "  (≈ " ^ decimal b ^ ")");
         print_endline ("измеренное наибольшее отклонение:   " ^ shown dev ^ "  (≈ " ^ decimal dev ^ ") на " ^ string_of_int np ^ " точках");
         Printf.printf "точек с сертификатом:               %d из %d\n" cpts np;
         Printf.printf "точек с совпавшим ответом:          %d из %d\n" agree np;
         (match cbox, boxes with
          | Some c, Some bx -> Printf.printf "коробок с сертификатом:             %d из %d\n" c (List.length bx)
          | _ -> ());
         (match corr with
          | Some (o, q) -> Printf.printf "верных ответов: исходная сеть %d, квантованная %d из %d\n" o q np
          | None -> ());
         Printf.printf "время счёта (извлечённый код, qcheck): %.1f с\n" seconds
       with Fail m -> prerr_endline ("qcheck: ошибка: " ^ m); exit 1)
  | _ ->
      print_string "qcheck <задача.txt>\n  задачу пишет: node tools/quantization-trial/check-quantization.cjs <задача.json> --emit <задача.txt>\n";
      exit 2
