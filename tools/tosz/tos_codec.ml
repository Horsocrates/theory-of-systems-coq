
(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

type nat =
| O
| S of nat

(** val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option **)

let option_map f = function
| Some a -> Some (f a)
| None -> None

(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y

(** val length : 'a1 list -> nat **)

let rec length = function
| [] -> O
| _ :: l' -> S (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | [] -> m
  | a :: l1 -> a :: (app l1 m)

type comparison =
| Eq
| Lt
| Gt

(** val compOpp : comparison -> comparison **)

let compOpp = function
| Eq -> Eq
| Lt -> Gt
| Gt -> Lt

module Coq__1 = struct
 (** val add : nat -> nat -> nat **)

 let rec add n m =
   match n with
   | O -> m
   | S p -> S (add p m)
end
include Coq__1

(** val mul : nat -> nat -> nat **)

let rec mul n m =
  match n with
  | O -> O
  | S p -> add m (mul p m)

(** val sub : nat -> nat -> nat **)

let rec sub n m =
  match n with
  | O -> n
  | S k -> (match m with
            | O -> n
            | S l -> sub k l)

type positive =
| XI of positive
| XO of positive
| XH

type z =
| Z0
| Zpos of positive
| Zneg of positive

(** val gmax : ('a1 -> 'a1 -> comparison) -> 'a1 -> 'a1 -> 'a1 **)

let gmax cmp x y =
  match cmp x y with
  | Lt -> y
  | _ -> x

module Nat =
 struct
  (** val pred : nat -> nat **)

  let pred n = match n with
  | O -> n
  | S u -> u

  (** val add : nat -> nat -> nat **)

  let rec add n m =
    match n with
    | O -> m
    | S p -> S (add p m)

  (** val mul : nat -> nat -> nat **)

  let rec mul n m =
    match n with
    | O -> O
    | S p -> add m (mul p m)

  (** val sub : nat -> nat -> nat **)

  let rec sub n m =
    match n with
    | O -> n
    | S k -> (match m with
              | O -> n
              | S l -> sub k l)

  (** val eqb : nat -> nat -> bool **)

  let rec eqb n m =
    match n with
    | O -> (match m with
            | O -> true
            | S _ -> false)
    | S n' -> (match m with
               | O -> false
               | S m' -> eqb n' m')

  (** val leb : nat -> nat -> bool **)

  let rec leb n m =
    match n with
    | O -> true
    | S n' -> (match m with
               | O -> false
               | S m' -> leb n' m')

  (** val ltb : nat -> nat -> bool **)

  let ltb n m =
    leb (S n) m

  (** val compare : nat -> nat -> comparison **)

  let rec compare n m =
    match n with
    | O -> (match m with
            | O -> Eq
            | S _ -> Lt)
    | S n' -> (match m with
               | O -> Gt
               | S m' -> compare n' m')

  (** val even : nat -> bool **)

  let rec even = function
  | O -> true
  | S n0 -> (match n0 with
             | O -> false
             | S n' -> even n')

  (** val odd : nat -> bool **)

  let odd n =
    negb (even n)

  (** val pow : nat -> nat -> nat **)

  let rec pow n = function
  | O -> S O
  | S m0 -> mul n (pow n m0)

  (** val divmod : nat -> nat -> nat -> nat -> nat * nat **)

  let rec divmod x y q0 u =
    match x with
    | O -> (q0, u)
    | S x' ->
      (match u with
       | O -> divmod x' y (S q0) y
       | S u' -> divmod x' y q0 u')

  (** val div : nat -> nat -> nat **)

  let div x y = match y with
  | O -> y
  | S y' -> fst (divmod x y' O y')

  (** val modulo : nat -> nat -> nat **)

  let modulo x = function
  | O -> x
  | S y' -> sub y' (snd (divmod x y' O y'))

  (** val log2_iter : nat -> nat -> nat -> nat -> nat **)

  let rec log2_iter k p q0 r =
    match k with
    | O -> p
    | S k' ->
      (match r with
       | O -> log2_iter k' (S p) (S q0) q0
       | S r' -> log2_iter k' p (S q0) r')

  (** val log2 : nat -> nat **)

  let log2 n =
    log2_iter (pred n) O (S O) O

  (** val div2 : nat -> nat **)

  let rec div2 = function
  | O -> O
  | S n0 -> (match n0 with
             | O -> O
             | S n' -> S (div2 n'))

  (** val testbit : nat -> nat -> bool **)

  let rec testbit a = function
  | O -> odd a
  | S n0 -> testbit (div2 a) n0

  (** val log2_up : nat -> nat **)

  let log2_up a =
    match compare (S O) a with
    | Lt -> S (log2 (pred a))
    | _ -> O
 end

module Pos =
 struct
  (** val succ : positive -> positive **)

  let rec succ = function
  | XI p -> XO (succ p)
  | XO p -> XI p
  | XH -> XO XH

  (** val add : positive -> positive -> positive **)

  let rec add x y =
    match x with
    | XI p ->
      (match y with
       | XI q0 -> XO (add_carry p q0)
       | XO q0 -> XI (add p q0)
       | XH -> XO (succ p))
    | XO p ->
      (match y with
       | XI q0 -> XI (add p q0)
       | XO q0 -> XO (add p q0)
       | XH -> XI p)
    | XH -> (match y with
             | XI q0 -> XO (succ q0)
             | XO q0 -> XI q0
             | XH -> XO XH)

  (** val add_carry : positive -> positive -> positive **)

  and add_carry x y =
    match x with
    | XI p ->
      (match y with
       | XI q0 -> XI (add_carry p q0)
       | XO q0 -> XO (add_carry p q0)
       | XH -> XI (succ p))
    | XO p ->
      (match y with
       | XI q0 -> XO (add_carry p q0)
       | XO q0 -> XI (add p q0)
       | XH -> XO (succ p))
    | XH ->
      (match y with
       | XI q0 -> XI (succ q0)
       | XO q0 -> XO (succ q0)
       | XH -> XI XH)

  (** val pred_double : positive -> positive **)

  let rec pred_double = function
  | XI p -> XI (XO p)
  | XO p -> XI (pred_double p)
  | XH -> XH

  type mask =
  | IsNul
  | IsPos of positive
  | IsNeg

  (** val mul : positive -> positive -> positive **)

  let rec mul x y =
    match x with
    | XI p -> add y (XO (mul p y))
    | XO p -> XO (mul p y)
    | XH -> y

  (** val compare_cont : comparison -> positive -> positive -> comparison **)

  let rec compare_cont r x y =
    match x with
    | XI p ->
      (match y with
       | XI q0 -> compare_cont r p q0
       | XO q0 -> compare_cont Gt p q0
       | XH -> Gt)
    | XO p ->
      (match y with
       | XI q0 -> compare_cont Lt p q0
       | XO q0 -> compare_cont r p q0
       | XH -> Gt)
    | XH -> (match y with
             | XH -> r
             | _ -> Lt)

  (** val compare : positive -> positive -> comparison **)

  let compare =
    compare_cont Eq

  (** val iter_op : ('a1 -> 'a1 -> 'a1) -> positive -> 'a1 -> 'a1 **)

  let rec iter_op op p a =
    match p with
    | XI p0 -> op a (iter_op op p0 (op a a))
    | XO p0 -> iter_op op p0 (op a a)
    | XH -> a

  (** val to_nat : positive -> nat **)

  let to_nat x =
    iter_op Coq__1.add x (S O)

  (** val of_succ_nat : nat -> positive **)

  let rec of_succ_nat = function
  | O -> XH
  | S x -> succ (of_succ_nat x)
 end

module Coq_Pos =
 struct
  (** val succ : positive -> positive **)

  let rec succ = function
  | XI p -> XO (succ p)
  | XO p -> XI p
  | XH -> XO XH

  (** val add : positive -> positive -> positive **)

  let rec add x y =
    match x with
    | XI p ->
      (match y with
       | XI q0 -> XO (add_carry p q0)
       | XO q0 -> XI (add p q0)
       | XH -> XO (succ p))
    | XO p ->
      (match y with
       | XI q0 -> XI (add p q0)
       | XO q0 -> XO (add p q0)
       | XH -> XI p)
    | XH -> (match y with
             | XI q0 -> XO (succ q0)
             | XO q0 -> XI q0
             | XH -> XO XH)

  (** val add_carry : positive -> positive -> positive **)

  and add_carry x y =
    match x with
    | XI p ->
      (match y with
       | XI q0 -> XI (add_carry p q0)
       | XO q0 -> XO (add_carry p q0)
       | XH -> XI (succ p))
    | XO p ->
      (match y with
       | XI q0 -> XO (add_carry p q0)
       | XO q0 -> XI (add p q0)
       | XH -> XO (succ p))
    | XH ->
      (match y with
       | XI q0 -> XI (succ q0)
       | XO q0 -> XO (succ q0)
       | XH -> XI XH)

  (** val pred_double : positive -> positive **)

  let rec pred_double = function
  | XI p -> XI (XO p)
  | XO p -> XI (pred_double p)
  | XH -> XH

  type mask = Pos.mask =
  | IsNul
  | IsPos of positive
  | IsNeg

  (** val succ_double_mask : mask -> mask **)

  let succ_double_mask = function
  | IsNul -> IsPos XH
  | IsPos p -> IsPos (XI p)
  | IsNeg -> IsNeg

  (** val double_mask : mask -> mask **)

  let double_mask = function
  | IsPos p -> IsPos (XO p)
  | x0 -> x0

  (** val double_pred_mask : positive -> mask **)

  let double_pred_mask = function
  | XI p -> IsPos (XO (XO p))
  | XO p -> IsPos (XO (pred_double p))
  | XH -> IsNul

  (** val sub_mask : positive -> positive -> mask **)

  let rec sub_mask x y =
    match x with
    | XI p ->
      (match y with
       | XI q0 -> double_mask (sub_mask p q0)
       | XO q0 -> succ_double_mask (sub_mask p q0)
       | XH -> IsPos (XO p))
    | XO p ->
      (match y with
       | XI q0 -> succ_double_mask (sub_mask_carry p q0)
       | XO q0 -> double_mask (sub_mask p q0)
       | XH -> IsPos (pred_double p))
    | XH -> (match y with
             | XH -> IsNul
             | _ -> IsNeg)

  (** val sub_mask_carry : positive -> positive -> mask **)

  and sub_mask_carry x y =
    match x with
    | XI p ->
      (match y with
       | XI q0 -> succ_double_mask (sub_mask_carry p q0)
       | XO q0 -> double_mask (sub_mask p q0)
       | XH -> IsPos (pred_double p))
    | XO p ->
      (match y with
       | XI q0 -> double_mask (sub_mask_carry p q0)
       | XO q0 -> succ_double_mask (sub_mask_carry p q0)
       | XH -> double_pred_mask p)
    | XH -> IsNeg

  (** val sub : positive -> positive -> positive **)

  let sub x y =
    match sub_mask x y with
    | IsPos z0 -> z0
    | _ -> XH

  (** val mul : positive -> positive -> positive **)

  let rec mul x y =
    match x with
    | XI p -> add y (XO (mul p y))
    | XO p -> XO (mul p y)
    | XH -> y

  (** val compare_cont : comparison -> positive -> positive -> comparison **)

  let rec compare_cont r x y =
    match x with
    | XI p ->
      (match y with
       | XI q0 -> compare_cont r p q0
       | XO q0 -> compare_cont Gt p q0
       | XH -> Gt)
    | XO p ->
      (match y with
       | XI q0 -> compare_cont Lt p q0
       | XO q0 -> compare_cont r p q0
       | XH -> Gt)
    | XH -> (match y with
             | XH -> r
             | _ -> Lt)

  (** val compare : positive -> positive -> comparison **)

  let compare =
    compare_cont Eq

  (** val iter_op : ('a1 -> 'a1 -> 'a1) -> positive -> 'a1 -> 'a1 **)

  let rec iter_op op p a =
    match p with
    | XI p0 -> op a (iter_op op p0 (op a a))
    | XO p0 -> iter_op op p0 (op a a)
    | XH -> a

  (** val to_nat : positive -> nat **)

  let to_nat x =
    iter_op Coq__1.add x (S O)

  (** val size_nat : positive -> nat **)

  let rec size_nat = function
  | XI p0 -> S (size_nat p0)
  | XO p0 -> S (size_nat p0)
  | XH -> S O

  (** val ggcdn :
      nat -> positive -> positive -> positive * (positive * positive) **)

  let rec ggcdn n a b =
    match n with
    | O -> (XH, (a, b))
    | S n0 ->
      (match a with
       | XI a' ->
         (match b with
          | XI b' ->
            (match compare a' b' with
             | Eq -> (a, (XH, XH))
             | Lt ->
               let (g, p) = ggcdn n0 (sub b' a') a in
               let (ba, aa) = p in (g, (aa, (add aa (XO ba))))
             | Gt ->
               let (g, p) = ggcdn n0 (sub a' b') b in
               let (ab, bb) = p in (g, ((add bb (XO ab)), bb)))
          | XO b0 ->
            let (g, p) = ggcdn n0 a b0 in
            let (aa, bb) = p in (g, (aa, (XO bb)))
          | XH -> (XH, (a, XH)))
       | XO a0 ->
         (match b with
          | XI _ ->
            let (g, p) = ggcdn n0 a0 b in
            let (aa, bb) = p in (g, ((XO aa), bb))
          | XO b0 -> let (g, p) = ggcdn n0 a0 b0 in ((XO g), p)
          | XH -> (XH, (a, XH)))
       | XH -> (XH, (XH, b)))

  (** val ggcd : positive -> positive -> positive * (positive * positive) **)

  let ggcd a b =
    ggcdn (Coq__1.add (size_nat a) (size_nat b)) a b

  (** val of_nat : nat -> positive **)

  let rec of_nat = function
  | O -> XH
  | S x -> (match x with
            | O -> XH
            | S _ -> succ (of_nat x))
 end

module Z =
 struct
  (** val double : z -> z **)

  let double = function
  | Z0 -> Z0
  | Zpos p -> Zpos (XO p)
  | Zneg p -> Zneg (XO p)

  (** val succ_double : z -> z **)

  let succ_double = function
  | Z0 -> Zpos XH
  | Zpos p -> Zpos (XI p)
  | Zneg p -> Zneg (Pos.pred_double p)

  (** val pred_double : z -> z **)

  let pred_double = function
  | Z0 -> Zneg XH
  | Zpos p -> Zpos (Pos.pred_double p)
  | Zneg p -> Zneg (XI p)

  (** val pos_sub : positive -> positive -> z **)

  let rec pos_sub x y =
    match x with
    | XI p ->
      (match y with
       | XI q0 -> double (pos_sub p q0)
       | XO q0 -> succ_double (pos_sub p q0)
       | XH -> Zpos (XO p))
    | XO p ->
      (match y with
       | XI q0 -> pred_double (pos_sub p q0)
       | XO q0 -> double (pos_sub p q0)
       | XH -> Zpos (Pos.pred_double p))
    | XH ->
      (match y with
       | XI q0 -> Zneg (XO q0)
       | XO q0 -> Zneg (Pos.pred_double q0)
       | XH -> Z0)

  (** val add : z -> z -> z **)

  let add x y =
    match x with
    | Z0 -> y
    | Zpos x' ->
      (match y with
       | Z0 -> x
       | Zpos y' -> Zpos (Pos.add x' y')
       | Zneg y' -> pos_sub x' y')
    | Zneg x' ->
      (match y with
       | Z0 -> x
       | Zpos y' -> pos_sub y' x'
       | Zneg y' -> Zneg (Pos.add x' y'))

  (** val opp : z -> z **)

  let opp = function
  | Z0 -> Z0
  | Zpos x0 -> Zneg x0
  | Zneg x0 -> Zpos x0

  (** val sub : z -> z -> z **)

  let sub m n =
    add m (opp n)

  (** val mul : z -> z -> z **)

  let mul x y =
    match x with
    | Z0 -> Z0
    | Zpos x' ->
      (match y with
       | Z0 -> Z0
       | Zpos y' -> Zpos (Pos.mul x' y')
       | Zneg y' -> Zneg (Pos.mul x' y'))
    | Zneg x' ->
      (match y with
       | Z0 -> Z0
       | Zpos y' -> Zneg (Pos.mul x' y')
       | Zneg y' -> Zpos (Pos.mul x' y'))

  (** val compare : z -> z -> comparison **)

  let compare x y =
    match x with
    | Z0 -> (match y with
             | Z0 -> Eq
             | Zpos _ -> Lt
             | Zneg _ -> Gt)
    | Zpos x' -> (match y with
                  | Zpos y' -> Pos.compare x' y'
                  | _ -> Gt)
    | Zneg x' ->
      (match y with
       | Zneg y' -> compOpp (Pos.compare x' y')
       | _ -> Lt)

  (** val leb : z -> z -> bool **)

  let leb x y =
    match compare x y with
    | Gt -> false
    | _ -> true

  (** val ltb : z -> z -> bool **)

  let ltb x y =
    match compare x y with
    | Lt -> true
    | _ -> false

  (** val to_nat : z -> nat **)

  let to_nat = function
  | Zpos p -> Pos.to_nat p
  | _ -> O

  (** val of_nat : nat -> z **)

  let of_nat = function
  | O -> Z0
  | S n0 -> Zpos (Pos.of_succ_nat n0)

  (** val to_pos : z -> positive **)

  let to_pos = function
  | Zpos p -> p
  | _ -> XH

  (** val pos_div_eucl : positive -> z -> z * z **)

  let rec pos_div_eucl a b =
    match a with
    | XI a' ->
      let (q0, r) = pos_div_eucl a' b in
      let r' = add (mul (Zpos (XO XH)) r) (Zpos XH) in
      if ltb r' b
      then ((mul (Zpos (XO XH)) q0), r')
      else ((add (mul (Zpos (XO XH)) q0) (Zpos XH)), (sub r' b))
    | XO a' ->
      let (q0, r) = pos_div_eucl a' b in
      let r' = mul (Zpos (XO XH)) r in
      if ltb r' b
      then ((mul (Zpos (XO XH)) q0), r')
      else ((add (mul (Zpos (XO XH)) q0) (Zpos XH)), (sub r' b))
    | XH -> if leb (Zpos (XO XH)) b then (Z0, (Zpos XH)) else ((Zpos XH), Z0)

  (** val div_eucl : z -> z -> z * z **)

  let div_eucl a b =
    match a with
    | Z0 -> (Z0, Z0)
    | Zpos a' ->
      (match b with
       | Z0 -> (Z0, a)
       | Zpos _ -> pos_div_eucl a' b
       | Zneg b' ->
         let (q0, r) = pos_div_eucl a' (Zpos b') in
         (match r with
          | Z0 -> ((opp q0), Z0)
          | _ -> ((opp (add q0 (Zpos XH))), (add b r))))
    | Zneg a' ->
      (match b with
       | Z0 -> (Z0, a)
       | Zpos _ ->
         let (q0, r) = pos_div_eucl a' b in
         (match r with
          | Z0 -> ((opp q0), Z0)
          | _ -> ((opp (add q0 (Zpos XH))), (sub b r)))
       | Zneg b' -> let (q0, r) = pos_div_eucl a' (Zpos b') in (q0, (opp r)))

  (** val div : z -> z -> z **)

  let div a b =
    let (q0, _) = div_eucl a b in q0

  (** val modulo : z -> z -> z **)

  let modulo a b =
    let (_, r) = div_eucl a b in r

  (** val sgn : z -> z **)

  let sgn = function
  | Z0 -> Z0
  | Zpos _ -> Zpos XH
  | Zneg _ -> Zneg XH

  (** val abs : z -> z **)

  let abs = function
  | Zneg p -> Zpos p
  | x -> x

  (** val ggcd : z -> z -> z * (z * z) **)

  let ggcd a b =
    match a with
    | Z0 -> ((abs b), (Z0, (sgn b)))
    | Zpos a0 ->
      (match b with
       | Z0 -> ((abs a), ((sgn a), Z0))
       | Zpos b0 ->
         let (g, p) = Coq_Pos.ggcd a0 b0 in
         let (aa, bb) = p in ((Zpos g), ((Zpos aa), (Zpos bb)))
       | Zneg b0 ->
         let (g, p) = Coq_Pos.ggcd a0 b0 in
         let (aa, bb) = p in ((Zpos g), ((Zpos aa), (Zneg bb))))
    | Zneg a0 ->
      (match b with
       | Z0 -> ((abs a), ((sgn a), Z0))
       | Zpos b0 ->
         let (g, p) = Coq_Pos.ggcd a0 b0 in
         let (aa, bb) = p in ((Zpos g), ((Zneg aa), (Zpos bb)))
       | Zneg b0 ->
         let (g, p) = Coq_Pos.ggcd a0 b0 in
         let (aa, bb) = p in ((Zpos g), ((Zneg aa), (Zneg bb))))
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l0 -> (f a) :: (map f l0)

(** val seq : nat -> nat -> nat list **)

let rec seq start = function
| O -> []
| S len0 -> start :: (seq (S start) len0)

(** val repeat : 'a1 -> nat -> 'a1 list **)

let rec repeat x = function
| O -> []
| S k -> x :: (repeat x k)

(** val nth : nat -> 'a1 list -> 'a1 -> 'a1 **)

let rec nth n l default =
  match n with
  | O -> (match l with
          | [] -> default
          | x :: _ -> x)
  | S m -> (match l with
            | [] -> default
            | _ :: l' -> nth m l' default)

(** val firstn : nat -> 'a1 list -> 'a1 list **)

let rec firstn n l =
  match n with
  | O -> []
  | S n0 -> (match l with
             | [] -> []
             | a :: l0 -> a :: (firstn n0 l0))

(** val skipn : nat -> 'a1 list -> 'a1 list **)

let rec skipn n l =
  match n with
  | O -> l
  | S n0 -> (match l with
             | [] -> []
             | _ :: l0 -> skipn n0 l0)

(** val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list **)

let rec flat_map f = function
| [] -> []
| x :: l0 -> app (f x) (flat_map f l0)

(** val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1 **)

let rec fold_right f a0 = function
| [] -> a0
| b :: l0 -> f b (fold_right f a0 l0)

(** val existsb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec existsb f = function
| [] -> false
| a :: l0 -> (||) (f a) (existsb f l0)

(** val forallb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec forallb f = function
| [] -> true
| a :: l0 -> (&&) (f a) (forallb f l0)

(** val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec filter f = function
| [] -> []
| x :: l0 -> if f x then x :: (filter f l0) else filter f l0

(** val z_lt_dec : z -> z -> bool **)

let z_lt_dec x y =
  match Z.compare x y with
  | Lt -> true
  | _ -> false

(** val z_lt_ge_dec : z -> z -> bool **)

let z_lt_ge_dec =
  z_lt_dec

(** val z_lt_le_dec : z -> z -> bool **)

let z_lt_le_dec =
  z_lt_ge_dec

type q = { qnum : z; qden : positive }

(** val inject_Z : z -> q **)

let inject_Z x =
  { qnum = x; qden = XH }

(** val qcompare : q -> q -> comparison **)

let qcompare p q0 =
  Z.compare (Z.mul p.qnum (Zpos q0.qden)) (Z.mul q0.qnum (Zpos p.qden))

(** val qle_bool : q -> q -> bool **)

let qle_bool x y =
  Z.leb (Z.mul x.qnum (Zpos y.qden)) (Z.mul y.qnum (Zpos x.qden))

(** val qplus : q -> q -> q **)

let qplus x y =
  { qnum = (Z.add (Z.mul x.qnum (Zpos y.qden)) (Z.mul y.qnum (Zpos x.qden)));
    qden = (Coq_Pos.mul x.qden y.qden) }

(** val qmult : q -> q -> q **)

let qmult x y =
  { qnum = (Z.mul x.qnum y.qnum); qden = (Coq_Pos.mul x.qden y.qden) }

(** val qopp : q -> q **)

let qopp x =
  { qnum = (Z.opp x.qnum); qden = x.qden }

(** val qminus : q -> q -> q **)

let qminus x y =
  qplus x (qopp y)

(** val qinv : q -> q **)

let qinv x =
  match x.qnum with
  | Z0 -> { qnum = Z0; qden = XH }
  | Zpos p -> { qnum = (Zpos x.qden); qden = p }
  | Zneg p -> { qnum = (Zneg x.qden); qden = p }

(** val qdiv : q -> q -> q **)

let qdiv x y =
  qmult x (qinv y)

(** val qlt_le_dec : q -> q -> bool **)

let qlt_le_dec x y =
  z_lt_le_dec (Z.mul x.qnum (Zpos y.qden)) (Z.mul y.qnum (Zpos x.qden))

(** val qred : q -> q **)

let qred q0 =
  let { qnum = q1; qden = q2 } = q0 in
  let (r1, r2) = snd (Z.ggcd q1 (Zpos q2)) in
  { qnum = r1; qden = (Z.to_pos r2) }

(** val qabs : q -> q **)

let qabs x =
  let { qnum = n; qden = d } = x in { qnum = (Z.abs n); qden = d }

(** val qmax : q -> q -> q **)

let qmax =
  gmax qcompare

(** val weighted_sum : q list -> q list -> q **)

let rec weighted_sum values weights =
  match values with
  | [] -> { qnum = Z0; qden = XH }
  | v :: vs ->
    (match weights with
     | [] -> { qnum = Z0; qden = XH }
     | w :: ws -> qplus (qmult v w) (weighted_sum vs ws))

(** val relu : q -> q **)

let relu x =
  qmax { qnum = Z0; qden = XH } x

(** val neuron_linear : q list -> q list -> q -> q **)

let neuron_linear weights inputs bias =
  qplus (weighted_sum inputs weights) bias

(** val neuron_relu : q list -> q list -> q -> q **)

let neuron_relu weights inputs bias =
  relu (neuron_linear weights inputs bias)

type layer = (q list * q) list

(** val layer_forward : layer -> q list -> q list **)

let layer_forward layer0 inputs =
  map (fun wb -> neuron_relu (fst wb) inputs (snd wb)) layer0

(** val layer_linear : layer -> q list -> q list **)

let layer_linear layer0 inputs =
  map (fun wb -> neuron_linear (fst wb) inputs (snd wb)) layer0

(** val encode_list : ('a1 -> bool list) -> 'a1 list -> bool list **)

let encode_list =
  flat_map

(** val decode_n :
    (bool list -> ('a1 * bool list) option) -> nat -> bool list -> ('a1
    list * bool list) option **)

let rec decode_n dec1 n s =
  match n with
  | O -> Some ([], s)
  | S n' ->
    (match dec1 s with
     | Some p ->
       let (a, s') = p in
       (match decode_n dec1 n' s' with
        | Some p0 -> let (l, r) = p0 in Some ((a :: l), r)
        | None -> None)
     | None -> None)

(** val unary : nat -> bool list **)

let unary n =
  app (repeat true n) (false :: [])

(** val dec_unary : bool list -> (nat * bool list) option **)

let rec dec_unary = function
| [] -> None
| b :: r ->
  if b
  then (match dec_unary r with
        | Some p -> let (n, r') = p in Some ((S n), r')
        | None -> None)
  else Some (O, r)

(** val bin : nat -> nat -> bool list **)

let rec bin k n =
  match k with
  | O -> []
  | S k' ->
    app (bin k' (Nat.div n (S (S O))))
      ((Nat.eqb (Nat.modulo n (S (S O))) (S O)) :: [])

(** val dec_bin : nat -> bool list -> (nat * bool list) option **)

let rec dec_bin k s =
  match k with
  | O -> Some (O, s)
  | S k' ->
    (match dec_bin k' s with
     | Some p ->
       let (m, r) = p in
       (match r with
        | [] -> None
        | b :: r' -> Some ((add (mul (S (S O)) m) (if b then S O else O)), r'))
     | None -> None)

(** val rice : nat -> nat -> bool list **)

let rice k n =
  app (unary (Nat.div n (Nat.pow (S (S O)) k)))
    (bin k (Nat.modulo n (Nat.pow (S (S O)) k)))

(** val dec_rice : nat -> bool list -> (nat * bool list) option **)

let dec_rice k s =
  match dec_unary s with
  | Some p ->
    let (q0, r) = p in
    (match dec_bin k r with
     | Some p0 ->
       let (m, r') = p0 in Some ((add (mul q0 (Nat.pow (S (S O)) k)) m), r')
     | None -> None)
  | None -> None

(** val zig : z -> nat **)

let zig z0 =
  if Z.leb Z0 z0
  then Z.to_nat (Z.mul (Zpos (XO XH)) z0)
  else Z.to_nat (Z.sub (Z.mul (Zneg (XO XH)) z0) (Zpos XH))

(** val unzig : nat -> z **)

let unzig n =
  if Nat.even n
  then Z.of_nat (Nat.div n (S (S O)))
  else Z.sub (Z.opp (Z.of_nat (Nat.div n (S (S O))))) (Zpos XH)

(** val len_code : nat -> bool list **)

let len_code n =
  app (unary (Nat.log2 n)) (bin (S (Nat.log2 n)) n)

(** val dec_len : bool list -> (nat * bool list) option **)

let dec_len s =
  match dec_unary s with
  | Some p -> let (q0, r) = p in dec_bin (S q0) r
  | None -> None

(** val enc_z : nat -> z -> bool list **)

let enc_z k z0 =
  rice k (zig z0)

(** val dec_z : nat -> bool list -> (z * bool list) option **)

let dec_z k s =
  match dec_rice k s with
  | Some p -> let (n, r) = p in Some ((unzig n), r)
  | None -> None

(** val encode_stream : nat -> z list -> bool list **)

let encode_stream k l =
  app (len_code (length l)) (encode_list (enc_z k) l)

(** val decode_stream : nat -> bool list -> z list option **)

let decode_stream k s =
  match dec_len s with
  | Some p ->
    let (n, r) = p in
    (match decode_n (dec_z k) n r with
     | Some p0 ->
       let (l, l0) = p0 in (match l0 with
                            | [] -> Some l
                            | _ :: _ -> None)
     | None -> None)
  | None -> None

(** val s_fwd : z -> z -> z * z **)

let s_fwd a b =
  ((Z.div (Z.add a b) (Zpos (XO XH))), (Z.sub a b))

(** val s_inv : z -> z -> z * z **)

let s_inv s d =
  let a = Z.add s (Z.div (Z.add d (Zpos XH)) (Zpos (XO XH))) in
  (a, (Z.sub a d))

(** val avgs : z list -> z list **)

let rec avgs = function
| [] -> []
| a :: l -> (match l with
             | [] -> []
             | b :: t -> (fst (s_fwd a b)) :: (avgs t))

(** val diffs : z list -> z list **)

let rec diffs = function
| [] -> []
| a :: l -> (match l with
             | [] -> []
             | b :: t -> (snd (s_fwd a b)) :: (diffs t))

(** val merge_inv : z list -> z list -> z list **)

let rec merge_inv s d =
  match s with
  | [] -> []
  | s0 :: s' ->
    (match d with
     | [] -> []
     | d0 :: d' ->
       (fst (s_inv s0 d0)) :: ((snd (s_inv s0 d0)) :: (merge_inv s' d')))

(** val haar_encode : nat -> z list -> z list **)

let rec haar_encode k x =
  match k with
  | O -> x
  | S k' -> app (haar_encode k' (avgs x)) (diffs x)

(** val haar_decode : nat -> z list -> z list **)

let rec haar_decode k c =
  match k with
  | O -> c
  | S k' ->
    merge_inv (haar_decode k' (firstn (Nat.pow (S (S O)) k') c))
      (skipn (Nat.pow (S (S O)) k') c)

(** val levels : nat -> nat **)

let levels =
  Nat.log2_up

(** val pad : z list -> z list **)

let pad d =
  app d (repeat Z0 (sub (Nat.pow (S (S O)) (levels (length d))) (length d)))

(** val compress : nat -> z list -> bool list **)

let compress p d =
  app (unary p)
    (app (len_code (length d))
      (encode_stream p (haar_encode (levels (length d)) (pad d))))

(** val decompress : bool list -> z list option **)

let decompress s =
  match dec_unary s with
  | Some p0 ->
    let (p, s1) = p0 in
    (match dec_len s1 with
     | Some p1 ->
       let (n, s2) = p1 in
       (match decode_stream p s2 with
        | Some c -> Some (firstn n (haar_decode (Nat.log2 (length c)) c))
        | None -> None)
     | None -> None)
  | None -> None

(** val q_floor : q -> z **)

let q_floor x =
  let { qnum = n; qden = d } = x in Z.div n (Zpos d)

(** val quantize_index : q -> q -> z **)

let quantize_index x step =
  q_floor (qplus (qdiv x step) { qnum = (Zpos XH); qden = (XO XH) })

(** val quantize : q -> q -> q **)

let quantize x step =
  qmult (inject_Z (quantize_index x step)) step

(** val sum_abs : q list -> q **)

let rec sum_abs = function
| [] -> { qnum = Z0; qden = XH }
| w :: r' -> qplus (qabs w) (sum_abs r')

(** val layer_norm : layer -> q **)

let rec layer_norm = function
| [] -> { qnum = Z0; qden = XH }
| n :: l' -> qmax (sum_abs (fst n)) (layer_norm l')

(** val layer_bias : layer -> q **)

let rec layer_bias = function
| [] -> { qnum = Z0; qden = XH }
| n :: l' -> qmax (qabs (snd n)) (layer_bias l')

(** val step_eps : layer -> nat -> q -> q -> q -> q **)

let step_eps l n delta r eps =
  qplus
    (qplus (qmult (layer_norm l) eps)
      (qmult (qmult (inject_Z (Z.of_nat n)) delta) (qplus r eps)))
    delta

(** val step_box : layer -> q -> q **)

let step_box l r =
  qplus (qmult (layer_norm l) r) (layer_bias l)

(** val net_forward : layer list -> q list -> q list **)

let rec net_forward net x =
  match net with
  | [] -> x
  | l :: rest ->
    (match rest with
     | [] -> layer_linear l x
     | _ :: _ -> net_forward rest (layer_forward l x))

(** val net_bound : q list -> layer list -> nat -> q -> q -> q **)

let rec net_bound deltas net n r eps =
  match deltas with
  | [] -> eps
  | d :: ds ->
    (match net with
     | [] -> eps
     | l :: rest ->
       net_bound ds rest (length l) (step_box l r) (step_eps l n d r eps))

(** val quantize_neuron : q -> (q list * q) -> q list * q **)

let quantize_neuron step n =
  ((map (fun w -> quantize w step) (fst n)), (quantize (snd n) step))

(** val quantize_layer : q -> layer -> layer **)

let quantize_layer step l =
  map (quantize_neuron step) l

(** val quantize_net : q list -> layer list -> layer list **)

let rec quantize_net steps net =
  match steps with
  | [] -> []
  | s :: ss ->
    (match net with
     | [] -> []
     | l :: rest -> (quantize_layer s l) :: (quantize_net ss rest))

(** val half_steps : q list -> q list **)

let half_steps steps =
  map (fun s -> qmult s { qnum = (Zpos XH); qden = (XO XH) }) steps

(** val indices : q -> q list -> z list **)

let indices s d =
  map (fun x -> quantize_index x s) d

(** val restore : q -> z list -> q list **)

let restore s idx =
  map (fun z0 -> qmult (inject_Z z0) s) idx

(** val step_code : q -> bool list **)

let step_code s =
  app (len_code (Z.to_nat s.qnum)) (len_code (Coq_Pos.to_nat s.qden))

(** val dec_step : bool list -> (q * bool list) option **)

let dec_step bits =
  match dec_len bits with
  | Some p ->
    let (a, s1) = p in
    (match dec_len s1 with
     | Some p0 ->
       let (b, s2) = p0 in
       Some ({ qnum = (Z.of_nat a); qden = (Coq_Pos.of_nat b) }, s2)
     | None -> None)
  | None -> None

(** val compress_eps : nat -> q -> q list -> bool list **)

let compress_eps p eps d =
  app (step_code (qmult { qnum = (Zpos (XO XH)); qden = XH } eps))
    (compress p (indices (qmult { qnum = (Zpos (XO XH)); qden = XH } eps) d))

(** val decompress_eps : bool list -> q list option **)

let decompress_eps bits =
  match dec_step bits with
  | Some p ->
    let (s, rest) = p in
    (match decompress rest with
     | Some idx -> Some (restore s idx)
     | None -> None)
  | None -> None

(** val top_index : q list -> nat **)

let rec top_index = function
| [] -> O
| v :: r ->
  (match r with
   | [] -> O
   | _ :: _ ->
     if qlt_le_dec v (nth (top_index r) r { qnum = Z0; qden = XH })
     then S (top_index r)
     else O)

(** val ltb_Q : q -> q -> bool **)

let ltb_Q a b =
  if qlt_le_dec a b then true else false

(** val leads_from : nat -> nat -> q -> q -> q list -> bool **)

let rec leads_from k i m top = function
| [] -> true
| v :: r ->
  (&&) ((||) (Nat.eqb k i) (ltb_Q (qplus v m) top))
    (leads_from (S k) i m top r)

(** val leads_check : nat -> q -> q list -> bool **)

let leads_check i m y =
  (&&) (Nat.ltb i (length y))
    (leads_from O i m (nth i y { qnum = Z0; qden = XH }) y)

type iBox = (q * q) list

(** val ws_lo : iBox -> q list -> q **)

let rec ws_lo b r =
  match b with
  | [] -> { qnum = Z0; qden = XH }
  | iv :: b' ->
    (match r with
     | [] -> { qnum = Z0; qden = XH }
     | w :: r' ->
       qplus
         (if qlt_le_dec w { qnum = Z0; qden = XH }
          then qmult (snd iv) w
          else qmult (fst iv) w)
         (ws_lo b' r'))

(** val ws_hi : iBox -> q list -> q **)

let rec ws_hi b r =
  match b with
  | [] -> { qnum = Z0; qden = XH }
  | iv :: b' ->
    (match r with
     | [] -> { qnum = Z0; qden = XH }
     | w :: r' ->
       qplus
         (if qlt_le_dec w { qnum = Z0; qden = XH }
          then qmult (fst iv) w
          else qmult (snd iv) w)
         (ws_hi b' r'))

(** val layer_ibox : layer -> iBox -> iBox **)

let layer_ibox l b =
  map (fun n -> ((qplus (ws_lo b (fst n)) (snd n)),
    (qplus (ws_hi b (fst n)) (snd n)))) l

(** val relu_ibox : iBox -> iBox **)

let relu_ibox b =
  map (fun iv -> ((relu (fst iv)), (relu (snd iv)))) b

(** val net_ibox : layer list -> iBox -> iBox **)

let rec net_ibox net b =
  match net with
  | [] -> b
  | l :: rest ->
    (match rest with
     | [] -> layer_ibox l b
     | _ :: _ -> net_ibox rest (relu_ibox (layer_ibox l b)))

(** val ibox_leads_check : nat -> q -> iBox -> bool **)

let ibox_leads_check i m ob =
  (&&) (Nat.ltb i (length ob))
    (leads_from O i m
      (fst (nth i ob ({ qnum = Z0; qden = XH }, { qnum = Z0; qden = XH })))
      (map snd ob))

(** val ibox_within_check : q -> iBox -> bool **)

let ibox_within_check r b =
  forallb (fun iv -> (&&) (qle_bool (qopp r) (fst iv)) (qle_bool (snd iv) r))
    b

(** val certify : q list -> layer list -> iBox -> q -> nat -> bool **)

let certify steps net b r i =
  (&&)
    ((&&)
      ((&&)
        ((&&) (qle_bool { qnum = Z0; qden = XH } r)
          (Nat.eqb (length steps) (length net)))
        (forallb (fun s -> ltb_Q { qnum = Z0; qden = XH } s) steps))
      (ibox_within_check r b))
    (ibox_leads_check i
      (qmult { qnum = (Zpos (XO XH)); qden = XH }
        (net_bound (half_steps steps) net (length b) r { qnum = Z0; qden =
          XH }))
      (net_ibox net b))

(** val certify_point : q list -> layer list -> q list -> q -> nat -> bool **)

let certify_point steps net x r i =
  (&&)
    ((&&)
      ((&&)
        ((&&) (qle_bool { qnum = Z0; qden = XH } r)
          (Nat.eqb (length steps) (length net)))
        (forallb (fun s -> ltb_Q { qnum = Z0; qden = XH } s) steps))
      (forallb (fun a -> qle_bool (qabs a) r) x))
    (leads_check i
      (qmult { qnum = (Zpos (XO XH)); qden = XH }
        (net_bound (half_steps steps) net (length x) r { qnum = Z0; qden =
          XH }))
      (net_forward net x))

(** val deviation : q list -> q list -> q **)

let rec deviation y y' =
  match y with
  | [] -> { qnum = Z0; qden = XH }
  | a :: r ->
    (match y' with
     | [] -> { qnum = Z0; qden = XH }
     | a' :: r' -> qmax (qabs (qminus a a')) (deviation r r'))

(** val answer : layer list -> q list -> nat **)

let answer net x =
  top_index (net_forward net x)

(** val max_deviation : q list -> layer list -> q list list -> q **)

let max_deviation steps net pts =
  fold_right (fun x acc ->
    qmax
      (deviation (net_forward net x) (net_forward (quantize_net steps net) x))
      acc)
    { qnum = Z0; qden = XH } pts

(** val certified_points : q list -> layer list -> q -> q list list -> nat **)

let certified_points steps net r pts =
  length (filter (fun x -> certify_point steps net x r (answer net x)) pts)

(** val agreeing_points : q list -> layer list -> q list list -> nat **)

let agreeing_points steps net pts =
  length
    (filter (fun x ->
      Nat.eqb (answer (quantize_net steps net) x) (answer net x)) pts)

(** val correct_points : layer list -> (q list * nat) list -> nat **)

let correct_points net labelled =
  length (filter (fun p -> Nat.eqb (answer net (fst p)) (snd p)) labelled)

(** val box_certified : q list -> layer list -> q -> nat -> iBox -> bool **)

let box_certified steps net r classes b =
  existsb (fun i -> certify steps net b r i) (seq O classes)

(** val certified_boxes :
    q list -> layer list -> q -> nat -> iBox list -> nat **)

let certified_boxes steps net r classes boxes =
  length (filter (box_certified steps net r classes) boxes)

(** val points_ok : q -> nat -> q list list -> bool **)

let points_ok r n pts =
  forallb (fun x ->
    (&&) (forallb (fun a -> qle_bool (qabs a) r) x) (Nat.eqb (length x) n))
    pts

(** val bit : bool -> nat **)

let bit = function
| true -> S O
| false -> O

(** val byte_of_bits :
    bool -> bool -> bool -> bool -> bool -> bool -> bool -> bool -> nat **)

let byte_of_bits b7 b6 b5 b4 b3 b2 b1 b0 =
  add
    (add
      (add
        (add
          (add
            (add
              (add
                (mul (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                  (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                  (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                  (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                  (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                  (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                  (S (S (S (S (S (S (S (S (S
                  O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                  (bit b7))
                (mul (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                  (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                  (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                  (S (S (S (S (S
                  O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                  (bit b6)))
              (mul (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S
                O)))))))))))))))))))))))))))))))) (bit b5)))
            (mul (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              O)))))))))))))))) (bit b4)))
          (mul (S (S (S (S (S (S (S (S O)))))))) (bit b3)))
        (mul (S (S (S (S O)))) (bit b2)))
      (mul (S (S O)) (bit b1)))
    (bit b0)

(** val to_bytes : bool list -> nat list **)

let rec to_bytes = function
| [] -> []
| b7 :: l ->
  (match l with
   | [] -> []
   | b6 :: l0 ->
     (match l0 with
      | [] -> []
      | b5 :: l1 ->
        (match l1 with
         | [] -> []
         | b4 :: l2 ->
           (match l2 with
            | [] -> []
            | b3 :: l3 ->
              (match l3 with
               | [] -> []
               | b2 :: l4 ->
                 (match l4 with
                  | [] -> []
                  | b1 :: l5 ->
                    (match l5 with
                     | [] -> []
                     | b0 :: rest ->
                       (byte_of_bits b7 b6 b5 b4 b3 b2 b1 b0) :: (to_bytes
                                                                   rest))))))))

(** val bits_of_byte : nat -> bool list **)

let bits_of_byte n =
  (Nat.testbit n (S (S (S (S (S (S (S O)))))))) :: ((Nat.testbit n (S (S (S
                                                      (S (S (S O))))))) :: (
    (Nat.testbit n (S (S (S (S (S O)))))) :: ((Nat.testbit n (S (S (S (S
                                                O))))) :: ((Nat.testbit n (S
                                                             (S (S O)))) :: (
    (Nat.testbit n (S (S O))) :: ((Nat.testbit n (S O)) :: ((Nat.testbit n O) :: [])))))))

(** val of_bytes : nat list -> bool list **)

let of_bytes c =
  flat_map bits_of_byte c

(** val pad8 : bool list -> bool list **)

let pad8 s =
  app s
    (repeat false
      (Nat.modulo
        (sub (S (S (S (S (S (S (S (S O))))))))
          (Nat.modulo (length s) (S (S (S (S (S (S (S (S O))))))))))
        (S (S (S (S (S (S (S (S O))))))))))

(** val frame : bool list -> bool list **)

let frame s =
  pad8 (app (len_code (length s)) s)

(** val unframe : bool list -> bool list option **)

let unframe t =
  match dec_len t with
  | Some p ->
    let (n, rest) = p in
    if Nat.leb n (length rest) then Some (firstn n rest) else None
  | None -> None

(** val to_file : bool list -> nat list **)

let to_file s =
  to_bytes (frame s)

(** val from_file : nat list -> bool list option **)

let from_file c =
  unframe (of_bytes c)

(** val sample16 : nat -> nat -> z **)

let sample16 lo hi =
  let u =
    Z.add (Z.of_nat lo)
      (Z.mul (Zpos (XO (XO (XO (XO (XO (XO (XO (XO XH))))))))) (Z.of_nat hi))
  in
  if Z.ltb u (Zpos (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO
       (XO XH))))))))))))))))
  then u
  else Z.sub u (Zpos (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO
         (XO (XO XH)))))))))))))))))

(** val samples16 : nat list -> z list **)

let rec samples16 = function
| [] -> []
| lo :: l ->
  (match l with
   | [] -> []
   | hi :: rest -> (sample16 lo hi) :: (samples16 rest))

(** val bytes16 : z -> nat list **)

let bytes16 v =
  let u =
    Z.modulo v (Zpos (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO
      (XO (XO XH)))))))))))))))))
  in
  (Z.to_nat (Z.modulo u (Zpos (XO (XO (XO (XO (XO (XO (XO (XO XH))))))))))) :: (
  (Z.to_nat (Z.div u (Zpos (XO (XO (XO (XO (XO (XO (XO (XO XH))))))))))) :: [])

(** val unsamples16 : z list -> nat list **)

let unsamples16 d =
  flat_map bytes16 d

type content =
| CBytes of nat list
| CInts of z list
| CRationals of q list

(** val encode_bytes8 : nat -> nat list -> nat list **)

let encode_bytes8 p b =
  to_file (false :: (false :: (compress p (map Z.of_nat b))))

(** val encode_bytes16 : nat -> nat list -> nat list **)

let encode_bytes16 p b =
  to_file (false :: (true :: (compress p (samples16 b))))

(** val encode_ints : nat -> z list -> nat list **)

let encode_ints p d =
  to_file (true :: (false :: (compress p d)))

(** val encode_rationals : nat -> q -> q list -> nat list **)

let encode_rationals p eps d =
  to_file (true :: (true :: (compress_eps p eps d)))

(** val decode : nat list -> content option **)

let decode c =
  match from_file c with
  | Some l ->
    (match l with
     | [] -> None
     | b :: l0 ->
       if b
       then (match l0 with
             | [] -> None
             | b0 :: s ->
               if b0
               then option_map (fun x -> CRationals x) (decompress_eps s)
               else option_map (fun x -> CInts x) (decompress s))
       else (match l0 with
             | [] -> None
             | b0 :: s ->
               if b0
               then option_map (fun d -> CBytes (unsamples16 d))
                      (decompress s)
               else option_map (fun d -> CBytes (map Z.to_nat d))
                      (decompress s)))
  | None -> None
