
val negb : bool -> bool

type nat =
| O
| S of nat

val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> nat

val app : 'a1 list -> 'a1 list -> 'a1 list

type comparison =
| Eq
| Lt
| Gt

val compOpp : comparison -> comparison

val add : nat -> nat -> nat

val mul : nat -> nat -> nat

val sub : nat -> nat -> nat

type positive =
| XI of positive
| XO of positive
| XH

type z =
| Z0
| Zpos of positive
| Zneg of positive

val gmax : ('a1 -> 'a1 -> comparison) -> 'a1 -> 'a1 -> 'a1

module Nat :
 sig
  val pred : nat -> nat

  val add : nat -> nat -> nat

  val mul : nat -> nat -> nat

  val sub : nat -> nat -> nat

  val eqb : nat -> nat -> bool

  val leb : nat -> nat -> bool

  val ltb : nat -> nat -> bool

  val compare : nat -> nat -> comparison

  val even : nat -> bool

  val odd : nat -> bool

  val pow : nat -> nat -> nat

  val divmod : nat -> nat -> nat -> nat -> nat * nat

  val div : nat -> nat -> nat

  val modulo : nat -> nat -> nat

  val log2_iter : nat -> nat -> nat -> nat -> nat

  val log2 : nat -> nat

  val div2 : nat -> nat

  val testbit : nat -> nat -> bool

  val log2_up : nat -> nat
 end

module Pos :
 sig
  val succ : positive -> positive

  val add : positive -> positive -> positive

  val add_carry : positive -> positive -> positive

  val pred_double : positive -> positive

  type mask =
  | IsNul
  | IsPos of positive
  | IsNeg

  val mul : positive -> positive -> positive

  val compare_cont : comparison -> positive -> positive -> comparison

  val compare : positive -> positive -> comparison

  val iter_op : ('a1 -> 'a1 -> 'a1) -> positive -> 'a1 -> 'a1

  val to_nat : positive -> nat

  val of_succ_nat : nat -> positive
 end

module Coq_Pos :
 sig
  val succ : positive -> positive

  val add : positive -> positive -> positive

  val add_carry : positive -> positive -> positive

  val pred_double : positive -> positive

  type mask = Pos.mask =
  | IsNul
  | IsPos of positive
  | IsNeg

  val succ_double_mask : mask -> mask

  val double_mask : mask -> mask

  val double_pred_mask : positive -> mask

  val sub_mask : positive -> positive -> mask

  val sub_mask_carry : positive -> positive -> mask

  val sub : positive -> positive -> positive

  val mul : positive -> positive -> positive

  val compare_cont : comparison -> positive -> positive -> comparison

  val compare : positive -> positive -> comparison

  val iter_op : ('a1 -> 'a1 -> 'a1) -> positive -> 'a1 -> 'a1

  val to_nat : positive -> nat

  val size_nat : positive -> nat

  val ggcdn : nat -> positive -> positive -> positive * (positive * positive)

  val ggcd : positive -> positive -> positive * (positive * positive)

  val of_nat : nat -> positive
 end

module Z :
 sig
  val double : z -> z

  val succ_double : z -> z

  val pred_double : z -> z

  val pos_sub : positive -> positive -> z

  val add : z -> z -> z

  val opp : z -> z

  val sub : z -> z -> z

  val mul : z -> z -> z

  val compare : z -> z -> comparison

  val leb : z -> z -> bool

  val ltb : z -> z -> bool

  val to_nat : z -> nat

  val of_nat : nat -> z

  val to_pos : z -> positive

  val pos_div_eucl : positive -> z -> z * z

  val div_eucl : z -> z -> z * z

  val div : z -> z -> z

  val modulo : z -> z -> z

  val sgn : z -> z

  val abs : z -> z

  val ggcd : z -> z -> z * (z * z)
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : nat -> nat -> nat list

val repeat : 'a1 -> nat -> 'a1 list

val nth : nat -> 'a1 list -> 'a1 -> 'a1

val firstn : nat -> 'a1 list -> 'a1 list

val skipn : nat -> 'a1 list -> 'a1 list

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val z_lt_dec : z -> z -> bool

val z_lt_ge_dec : z -> z -> bool

val z_lt_le_dec : z -> z -> bool

type q = { qnum : z; qden : positive }

val inject_Z : z -> q

val qcompare : q -> q -> comparison

val qle_bool : q -> q -> bool

val qplus : q -> q -> q

val qmult : q -> q -> q

val qopp : q -> q

val qminus : q -> q -> q

val qinv : q -> q

val qdiv : q -> q -> q

val qlt_le_dec : q -> q -> bool

val qred : q -> q

val qabs : q -> q

val qmax : q -> q -> q

val weighted_sum : q list -> q list -> q

val relu : q -> q

val neuron_linear : q list -> q list -> q -> q

val neuron_relu : q list -> q list -> q -> q

type layer = (q list * q) list

val layer_forward : layer -> q list -> q list

val layer_linear : layer -> q list -> q list

val encode_list : ('a1 -> bool list) -> 'a1 list -> bool list

val decode_n :
  (bool list -> ('a1 * bool list) option) -> nat -> bool list -> ('a1
  list * bool list) option

val unary : nat -> bool list

val dec_unary : bool list -> (nat * bool list) option

val bin : nat -> nat -> bool list

val dec_bin : nat -> bool list -> (nat * bool list) option

val rice : nat -> nat -> bool list

val dec_rice : nat -> bool list -> (nat * bool list) option

val zig : z -> nat

val unzig : nat -> z

val len_code : nat -> bool list

val dec_len : bool list -> (nat * bool list) option

val enc_z : nat -> z -> bool list

val dec_z : nat -> bool list -> (z * bool list) option

val encode_stream : nat -> z list -> bool list

val decode_stream : nat -> bool list -> z list option

val s_fwd : z -> z -> z * z

val s_inv : z -> z -> z * z

val avgs : z list -> z list

val diffs : z list -> z list

val merge_inv : z list -> z list -> z list

val haar_encode : nat -> z list -> z list

val haar_decode : nat -> z list -> z list

val levels : nat -> nat

val pad : z list -> z list

val compress : nat -> z list -> bool list

val decompress : bool list -> z list option

val q_floor : q -> z

val quantize_index : q -> q -> z

val quantize : q -> q -> q

val sum_abs : q list -> q

val layer_norm : layer -> q

val layer_bias : layer -> q

val step_eps : layer -> nat -> q -> q -> q -> q

val step_box : layer -> q -> q

val net_forward : layer list -> q list -> q list

val net_bound : q list -> layer list -> nat -> q -> q -> q

val quantize_neuron : q -> (q list * q) -> q list * q

val quantize_layer : q -> layer -> layer

val quantize_net : q list -> layer list -> layer list

val half_steps : q list -> q list

val indices : q -> q list -> z list

val restore : q -> z list -> q list

val step_code : q -> bool list

val dec_step : bool list -> (q * bool list) option

val compress_eps : nat -> q -> q list -> bool list

val decompress_eps : bool list -> q list option

val top_index : q list -> nat

val ltb_Q : q -> q -> bool

val leads_from : nat -> nat -> q -> q -> q list -> bool

val leads_check : nat -> q -> q list -> bool

type iBox = (q * q) list

val ws_lo : iBox -> q list -> q

val ws_hi : iBox -> q list -> q

val layer_ibox : layer -> iBox -> iBox

val relu_ibox : iBox -> iBox

val net_ibox : layer list -> iBox -> iBox

val ibox_leads_check : nat -> q -> iBox -> bool

val ibox_within_check : q -> iBox -> bool

val certify : q list -> layer list -> iBox -> q -> nat -> bool

val certify_point : q list -> layer list -> q list -> q -> nat -> bool

val deviation : q list -> q list -> q

val answer : layer list -> q list -> nat

val max_deviation : q list -> layer list -> q list list -> q

val certified_points : q list -> layer list -> q -> q list list -> nat

val agreeing_points : q list -> layer list -> q list list -> nat

val correct_points : layer list -> (q list * nat) list -> nat

val box_certified : q list -> layer list -> q -> nat -> iBox -> bool

val certified_boxes : q list -> layer list -> q -> nat -> iBox list -> nat

val points_ok : q -> nat -> q list list -> bool

val bit : bool -> nat

val byte_of_bits :
  bool -> bool -> bool -> bool -> bool -> bool -> bool -> bool -> nat

val to_bytes : bool list -> nat list

val bits_of_byte : nat -> bool list

val of_bytes : nat list -> bool list

val pad8 : bool list -> bool list

val frame : bool list -> bool list

val unframe : bool list -> bool list option

val to_file : bool list -> nat list

val from_file : nat list -> bool list option

val sample16 : nat -> nat -> z

val samples16 : nat list -> z list

val bytes16 : z -> nat list

val unsamples16 : z list -> nat list

type content =
| CBytes of nat list
| CInts of z list
| CRationals of q list

val encode_bytes8 : nat -> nat list -> nat list

val encode_bytes16 : nat -> nat list -> nat list

val encode_ints : nat -> z list -> nat list

val encode_rationals : nat -> q -> q list -> nat list

val decode : nat list -> content option
