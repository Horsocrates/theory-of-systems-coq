(* Extract.v — extraction of the proved file container and of the quantization checkers for
   tools/tosz (step C5 of the plan "compression with a machine-checked guarantee").

   Only ExtrOcamlBasic is loaded: it maps bool, option, list, pairs and unit to the OCaml types of
   the same shape.  Numbers stay the inductive structures of the proofs: nat (unary), positive,
   Z, Q.

   Run in a scratch folder, never inside the repository (coqc leaves .vo, .glob and other
   products next to the file):

     copy Extract.v <scratch folder>
     cd <scratch folder>
     coqc -Q <built corpus>/src ToS Extract.v        ->  tos_codec.ml, tos_codec.mli

   The two produced files are put into tools/tosz/ as they are; they are not edited by hand.
   This file is not part of _CoqProject. *)
From Stdlib Require Import QArith Qabs ZArith List Bool.
From Stdlib Require Import Extraction ExtrOcamlBasic.
From ToS Require Import stdlib.NeuralNet.
From ToS Require Import stdlib.compression.PrefixCodeRoundtrip.
From ToS Require Import stdlib.compression.IntegerHaarLossless.
From ToS Require Import stdlib.compression.LosslessCodec.
From ToS Require Import stdlib.compression.BoundedErrorCodec.
From ToS Require Import stdlib.compression.WeightPerturbationBound.
From ToS Require Import stdlib.compression.WeightQuantizationBound.
From ToS Require Import stdlib.compression.AnswerPreservation.
From ToS Require Import stdlib.compression.QuantizationTrial.
From ToS Require Import stdlib.compression.FileContainer.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "tos_codec.ml"
  (* the container: four writers and the one reader (FileContainer.v) *)
  encode_bytes8 encode_bytes16 encode_ints encode_rationals decode
  (* for the choice of the code parameter: the coefficients that the writers code *)
  haar_encode levels pad samples16 indices
  (* the quantization checkers (AnswerPreservation.v, QuantizationTrial.v) *)
  certify certify_point net_bound half_steps quantize_net
  max_deviation certified_points agreeing_points certified_boxes correct_points
  points_ok ltb_Q
  (* exact arithmetic for reading decimal records and for checking the tolerance *)
  Qred Qle_bool Qabs.Qabs Qminus Qmult Z.add Z.mul Z.div.
