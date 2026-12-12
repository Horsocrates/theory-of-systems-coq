(* tosz.ml — a file compressor around the proved container (step C5 of the plan
   "compression with a machine-checked guarantee").

     tosz c8  <input> <output>              any file, as a series of bytes
     tosz c16 <input> <output>              a file of 16-bit samples, low byte first
     tosz ci  <input.txt> <output>          a series of integers, one per line
     tosz cq  <tolerance> <input.txt> <output>
                                            a series of decimal numbers kept within the tolerance
     tosz d   <input> <output>              decompress; the kind of content is read off the record
     tosz k8 | k16 | ki <input> <output.txt>, tosz kq <tolerance> <input.txt> <output.txt>
                                            print what the codec gives to compress: the series of
                                            integers and its Haar coefficients (no record is made)

   The writers and the reader are the extracted definitions of FileContainer.v (module
   Tos_codec): encode_bytes8, encode_bytes16, encode_ints, encode_rationals and decode.  Proved
   there: the reader returns the file byte for byte, the integers exactly, every rational within
   the tolerance; every written value is a byte.

   Not proved (this file): reading and writing files, the passage between OCaml numbers and the
   nat, Z, Q of the proofs, the reading and printing of decimal records, the choice of the code
   parameter.  Therefore after every compression the program reads the written file back from
   the disk, runs the extracted decode on it and compares the result with the input: the bytes
   (c8, c16) and the integers (ci) must be equal, every rational (cq) must lie within the
   tolerance.  Only then is the record renamed to <output>; otherwise it is removed and the
   program ends with a non-zero code.  The check closes the unproved part for the given file. *)

open Tos_codec

exception Fail of string

let fail fmt = Printf.ksprintf (fun s -> raise (Fail s)) fmt

(* ------------------------------------------------------------------------------------------ *)
(* Numbers: OCaml int <-> nat, positive, Z, Q of the proofs                                    *)
(* ------------------------------------------------------------------------------------------ *)

let nat_of_int n =
  if n < 0 then fail "внутренняя ошибка: отрицательное натуральное";
  let rec go acc k = if k = 0 then acc else go (S acc) (k - 1) in
  go O n

let int_of_nat n =
  let rec go acc = function O -> acc | S m -> go (acc + 1) m in
  go 0 n

(* the 256 byte values, shared: a file of bytes becomes a list of pointers into this table *)
let byte_nat =
  let t = Array.make 256 O in
  for i = 1 to 255 do t.(i) <- S t.(i - 1) done;
  t

let rec pos_of_int n =
  if n <= 1 then XH else if n land 1 = 0 then XO (pos_of_int (n lsr 1)) else XI (pos_of_int (n lsr 1))

let z_of_int n = if n = 0 then Z0 else if n > 0 then Zpos (pos_of_int n) else Zneg (pos_of_int (-n))

let int_of_pos p =
  let rec go = function
    | XH -> 1
    | XO p -> let v = go p in if v > max_int / 2 then fail "число не помещается в машинное целое" else 2 * v
    | XI p -> let v = go p in if v > (max_int - 1) / 2 then fail "число не помещается в машинное целое" else 2 * v + 1
  in
  go p

let int_of_z = function Z0 -> 0 | Zpos p -> int_of_pos p | Zneg p -> - (int_of_pos p)

let z_two = z_of_int 2
let z_five = z_of_int 5
let z_ten = z_of_int 10
let q_zero : q = { qnum = Z0; qden = XH }
let q_two : q = { qnum = Zpos (XO XH); qden = XH }

let is_digit c = c >= '0' && c <= '9'

(* a string of decimal digits as Z, exactly (the extracted Z.add and Z.mul) *)
let z_of_digits s =
  String.fold_left (fun acc c -> Z.add (Z.mul acc z_ten) (z_of_int (Char.code c - 48))) Z0 s

let rec z_pow b k = if k = 0 then z_of_int 1 else Z.mul b (z_pow b (k - 1))

(* Z as a decimal string, exactly *)
let string_of_z z =
  let neg, a = match z with Zneg p -> (true, Zpos p) | _ -> (false, z) in
  if a = Z0 then "0"
  else begin
    let rec go a acc = if a = Z0 then acc else go (Z.div a z_ten) (Char.chr (48 + int_of_z (Z.modulo a z_ten)) :: acc) in
    let digits = go a [] in
    (if neg then "-" else "") ^ String.of_seq (List.to_seq digits)
  end

(* an integer record:  -?[0-9]+  (a leading + is accepted) *)
let parse_int line =
  let n = String.length line in
  let neg, i0 = if n > 0 && line.[0] = '-' then (true, 1) else if n > 0 && line.[0] = '+' then (false, 1) else (false, 0) in
  let ds = String.sub line i0 (n - i0) in
  if ds = "" || not (String.for_all is_digit ds) then None
  else let z = z_of_digits ds in Some (if neg then Z.sub Z0 z else z)

(* a decimal record:  -?[0-9]+(.[0-9]+)?  as the rational number it names, exactly:
   12.345 is 12345 # 1000; no floating point *)
let parse_decimal line =
  let n = String.length line in
  let neg, i0 = if n > 0 && line.[0] = '-' then (true, 1) else if n > 0 && line.[0] = '+' then (false, 1) else (false, 0) in
  let body = String.sub line i0 (n - i0) in
  let ip, fp = match String.index_opt body '.' with
    | None -> (body, "")
    | Some k -> (String.sub body 0 k, String.sub body (k + 1) (String.length body - k - 1)) in
  if ip = "" || not (String.for_all is_digit ip) || not (String.for_all is_digit fp)
     || (String.contains body '.' && fp = "") then None
  else begin
    let num = z_of_digits (ip ^ fp) in
    let den = match z_pow z_ten (String.length fp) with Zpos p -> p | _ -> XH in
    Some ({ qnum = (if neg then Z.sub Z0 num else num); qden = den } : q)
  end

(* a rational number as an exact decimal record when its denominator is 2^a 5^b, else p/q *)
let decimal_of_q (x : q) =
  let x = qred x in
  let num = x.qnum and den = Zpos x.qden in
  let rec strip d k cnt = if Z.modulo d k = Z0 then strip (Z.div d k) k (cnt + 1) else (d, cnt) in
  let d1, a = strip den z_two 0 in
  let r, b = strip d1 z_five 0 in
  if r <> Zpos XH then string_of_z num ^ "/" ^ string_of_z den
  else begin
    let k = max a b in
    let n = Z.mul num (Z.mul (z_pow z_two (k - a)) (z_pow z_five (k - b))) in
    let neg = (match n with Zneg _ -> true | _ -> false) in
    let s = string_of_z (Z.abs n) in
    if k = 0 then (if neg then "-" else "") ^ s
    else begin
      let s = if String.length s <= k then String.make (k + 1 - String.length s) '0' ^ s else s in
      let l = String.length s in
      (if neg then "-" else "") ^ String.sub s 0 (l - k) ^ "." ^ String.sub s (l - k) k
    end
  end

(* ------------------------------------------------------------------------------------------ *)
(* Files                                                                                       *)
(* ------------------------------------------------------------------------------------------ *)

let read_file path =
  try In_channel.with_open_bin path In_channel.input_all
  with Sys_error e -> fail "не читается файл %s (%s)" path e

let write_file path s =
  try Out_channel.with_open_bin path (fun oc -> Out_channel.output_string oc s)
  with Sys_error e -> fail "не пишется файл %s (%s)" path e

let nats_of_string s = List.init (String.length s) (fun i -> byte_nat.(Char.code s.[i]))

let string_of_nats (c : nat list) =
  let b = Buffer.create 65536 in
  List.iter (fun n ->
      let v = int_of_nat n in
      if v > 255 then fail "внутренняя ошибка: записано значение %d, не байт" v;
      Buffer.add_char b (Char.chr v)) c;
  Buffer.contents b

(* the lines of a text file; a final newline closes the last line; \r before \n is dropped *)
let lines_of_string s =
  let ls = String.split_on_char '\n' s in
  let ls = match List.rev ls with "" :: rest -> List.rev rest | _ -> ls in
  List.map (fun l -> let n = String.length l in if n > 0 && l.[n - 1] = '\r' then String.sub l 0 (n - 1) else l) ls

let text_of_lines ls = String.concat "" (List.map (fun l -> l ^ "\n") ls)

(* ------------------------------------------------------------------------------------------ *)
(* The choice of the code parameter (not proved; the promise holds for every parameter)        *)
(* ------------------------------------------------------------------------------------------ *)

(* Natural numbers in the extracted code are unary: a coefficient c costs memory and time in
   proportion to |c|.  Above this bound the program declines. *)
let coefficient_limit = 4194304

(* the coefficients that the writers code: the Haar transform of the padded series *)
let coefficients (d : z list) = List.map int_of_z (haar_encode (levels (length d)) (pad d))

(* the length of the Rice code of the coefficients for p = 0 .. 24; the least wins *)
let choose_p (cs : int list) =
  let zig c = if c >= 0 then 2 * c else -2 * c - 1 in
  let zs = List.map zig cs in
  let top = List.fold_left max 0 zs in
  if top > coefficient_limit then
    fail "коэффициент %d больше %d: натуральные числа в доказанном коде унарные, сжатие заняло бы слишком много памяти и времени (уменьшите размах ряда или возьмите допуск крупнее)" top coefficient_limit;
  let cost p = List.fold_left (fun acc z -> acc + (z lsr p) + 1 + p) (p + 1) zs in
  let best = ref 0 and best_cost = ref (cost 0) in
  for p = 1 to 24 do
    let c = cost p in
    if c < !best_cost then begin best := p; best_cost := c end
  done;
  !best

(* ------------------------------------------------------------------------------------------ *)
(* Commands                                                                                    *)
(* ------------------------------------------------------------------------------------------ *)

let usage () =
  print_string
    "tosz — сжатие файлов доказанным контейнером (FileContainer.v)\n\
    \  tosz c8  <вход> <выход>                 любой файл как ряд байтов\n\
    \  tosz c16 <вход> <выход>                 файл 16-битных отсчётов, младший байт первым\n\
    \  tosz ci  <вход.txt> <выход>             ряд целых, по одному в строке\n\
    \  tosz cq  <допуск> <вход.txt> <выход>    ряд десятичных чисел с допуском (например 0.01)\n\
    \  tosz d   <вход> <выход>                 распаковать\n\
    \  tosz k8 | k16 | ki <вход> <выход.txt>   ряд, который получает compress, и его коэффициенты Хаара\n\
    \  tosz kq  <допуск> <вход.txt> <выход.txt> то же для ряда десятичных чисел (номера ступеней сетки)\n";
  exit 2

type kind = C8 | C16 | CI | CQ of q * string

let kind_name = function C8 -> "c8" | C16 -> "c16" | CI -> "ci" | CQ _ -> "cq"

let compress_cmd kind input output =
  let t0 = Sys.time () in
  let raw = read_file input in
  let p, record, check =
    match kind with
    | C8 ->
        let ints = List.init (String.length raw) (fun i -> Char.code raw.[i]) in
        let b = nats_of_string raw in
        let p = choose_p (coefficients (List.map z_of_int ints)) in
        let check = function
          | Some (CBytes b') ->
              if string_of_nats b' = raw then Printf.sprintf "файл побайтно равен исходному (байтов: %d)" (String.length raw)
              else fail "распакованные байты не равны исходным"
          | _ -> fail "decode не вернул ряд байтов" in
        (p, encode_bytes8 (nat_of_int p) b, check)
    | C16 ->
        if String.length raw mod 2 <> 0 then
          fail "длина файла %d байт нечётна: 16-битные отсчёты требуют чётного числа байтов (такой файл сжимается командой c8)" (String.length raw);
        let b = nats_of_string raw in
        let p = choose_p (coefficients (samples16 b)) in
        let check = function
          | Some (CBytes b') ->
              if string_of_nats b' = raw then Printf.sprintf "файл побайтно равен исходному (байтов: %d, отсчётов: %d)" (String.length raw) (String.length raw / 2)
              else fail "распакованные байты не равны исходным"
          | _ -> fail "decode не вернул ряд байтов" in
        (p, encode_bytes16 (nat_of_int p) b, check)
    | CI ->
        let ls = lines_of_string raw in
        let d = List.mapi (fun i l -> match parse_int l with
            | Some z -> z
            | None -> fail "строка %d: не целое число: %S" (i + 1) l) ls in
        let p = choose_p (coefficients d) in
        let check = function
          | Some (CInts d') ->
              if List.length d' <> List.length d || not (List.for_all2 (fun x y -> x = y) d d') then
                fail "распакованные целые не равны исходным";
              let text = text_of_lines (List.map string_of_z d') in
              if text = raw then Printf.sprintf "целые равны исходным (чисел: %d), текст побайтно равен исходному" (List.length d)
              else Printf.sprintf "целые равны исходным (чисел: %d); ВНИМАНИЕ: распакованный текст будет в обычной записи (без '+', без ведущих нулей, строки через \\n) и побайтно с исходным не совпадёт" (List.length d)
          | _ -> fail "decode не вернул ряд целых" in
        (p, encode_ints (nat_of_int p) d, check)
    | CQ (eps, eps_text) ->
        let ls = lines_of_string raw in
        let d = List.mapi (fun i l -> match parse_decimal l with
            | Some x -> x
            | None -> fail "строка %d: не десятичное число: %S" (i + 1) l) ls in
        let p = choose_p (List.map int_of_z (haar_encode (levels (length d)) (pad (indices (qmult q_two eps) d)))) in
        let check = function
          | Some (CRationals d') ->
              if List.length d' <> List.length d then fail "распаковано %d чисел вместо %d" (List.length d') (List.length d);
              let worst = ref q_zero in
              List.iteri (fun i (x, x') ->
                  let e = qabs (qminus x x') in
                  if not (qle_bool e eps) then
                    fail "строка %d: ошибка %s больше допуска %s" (i + 1) (decimal_of_q e) eps_text;
                  if qle_bool !worst e then worst := e) (List.combine d d');
              Printf.sprintf "все числа (%d) в пределах допуска %s; наибольшая ошибка %s" (List.length d) eps_text (decimal_of_q !worst)
          | _ -> fail "decode не вернул ряд рациональных чисел" in
        (p, encode_rationals (nat_of_int p) eps d, check)
  in
  let bytes = string_of_nats record in
  let t1 = Sys.time () in
  let part = output ^ ".part" in
  write_file part bytes;
  let verdict =
    try
      let back = read_file part in
      check (decode (nats_of_string back))
    with Fail m ->
      (try Sys.remove part with Sys_error _ -> ());
      fail "проверка распаковкой не прошла: %s; файл %s не записан" m output in
  let t2 = Sys.time () in
  (try if Sys.file_exists output then Sys.remove output; Sys.rename part output
   with Sys_error e -> fail "не удалось переименовать %s в %s (%s)" part output e);
  let n_in = String.length raw and n_out = String.length bytes in
  Printf.printf "tosz %s: %s -> %s\n" (kind_name kind) input output;
  Printf.printf "  вход %d байт, запись %d байт (%.1f%% исходного); параметр кода p = %d\n"
    n_in n_out (if n_in = 0 then 0.0 else 100.0 *. float_of_int n_out /. float_of_int n_in) p;
  Printf.printf "  проверка распаковкой (извлечённый decode): %s\n" verdict;
  Printf.printf "  время: сжатие %.2f с, проверка %.2f с\n" (t1 -. t0) (t2 -. t1)

(* ------------------------------------------------------------------------------------------ *)
(* What the codec writes (step "the limit of compression"): the series of integers that the     *)
(* writer gives to compress, and its Haar coefficients haar_encode (levels n) (pad series), both  *)
(* computed by the extracted code.  Output, one number per line: n; the n values of the series;  *)
(* N (the padded length); the N coefficients.  Read by tools/tosz/limit.cjs.                     *)
(* ------------------------------------------------------------------------------------------ *)

let series_cmd kind input output =
  let raw = read_file input in
  let s =
    match kind with
    | C8 -> List.map Z.of_nat (nats_of_string raw)
    | C16 ->
        if String.length raw mod 2 <> 0 then
          fail "длина файла %d байт нечётна: 16-битные отсчёты требуют чётного числа байтов" (String.length raw);
        samples16 (nats_of_string raw)
    | CI ->
        List.mapi (fun i l -> match parse_int l with
            | Some z -> z
            | None -> fail "строка %d: не целое число: %S" (i + 1) l) (lines_of_string raw)
    | CQ (eps, _) ->
        let d = List.mapi (fun i l -> match parse_decimal l with
            | Some x -> x
            | None -> fail "строка %d: не десятичное число: %S" (i + 1) l) (lines_of_string raw) in
        indices (qmult q_two eps) d
  in
  let cs = haar_encode (levels (length s)) (pad s) in
  let n = List.length s and big = List.length cs in
  let lines = (string_of_int n :: List.map string_of_z s) @ (string_of_int big :: List.map string_of_z cs) in
  write_file output (text_of_lines lines);
  let name = match kind with C8 -> "k8" | C16 -> "k16" | CI -> "ki" | CQ _ -> "kq" in
  Printf.printf "tosz %s: %s -> %s\n  ряд: %d чисел; коэффициентов Хаара: %d\n" name input output n big

let decompress_cmd input output =
  let t0 = Sys.time () in
  let raw = read_file input in
  let what, text =
    match decode (nats_of_string raw) with
    | None -> fail "запись %s не читается: это не файл tosz или он повреждён" input
    | Some (CBytes b) -> (Printf.sprintf "байты, %d" (List.length b), string_of_nats b)
    | Some (CInts d) -> (Printf.sprintf "целые, %d" (List.length d), text_of_lines (List.map string_of_z d))
    | Some (CRationals d) -> (Printf.sprintf "рациональные, %d" (List.length d), text_of_lines (List.map decimal_of_q d))
  in
  write_file output text;
  Printf.printf "tosz d: %s -> %s\n  содержимое: %s; выход %d байт; время %.2f с\n" input output what (String.length text) (Sys.time () -. t0)

let () =
  set_binary_mode_out stdout true;
  set_binary_mode_out stderr true;
  let args = List.tl (Array.to_list Sys.argv) in
  try
    match args with
    | ["c8"; i; o] -> compress_cmd C8 i o
    | ["c16"; i; o] -> compress_cmd C16 i o
    | ["ci"; i; o] -> compress_cmd CI i o
    | ["cq"; e; i; o] ->
        (match parse_decimal e with
         | Some eps when qle_bool eps q_zero = false -> compress_cmd (CQ (qred eps, e)) i o
         | _ -> fail "допуск должен быть положительной десятичной записью, например 0.01: %S" e)
    | ["d"; i; o] -> decompress_cmd i o
    | ["k8"; i; o] -> series_cmd C8 i o
    | ["k16"; i; o] -> series_cmd C16 i o
    | ["ki"; i; o] -> series_cmd CI i o
    | ["kq"; e; i; o] ->
        (match parse_decimal e with
         | Some eps when qle_bool eps q_zero = false -> series_cmd (CQ (qred eps, e)) i o
         | _ -> fail "допуск должен быть положительной десятичной записью, например 0.01: %S" e)
    | _ -> usage ()
  with Fail m ->
    prerr_endline ("tosz: ошибка: " ^ m);
    exit 1
