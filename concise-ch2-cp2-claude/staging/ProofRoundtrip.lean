import FullRoundtrip
import Concise.ConstructiveNProofDecoder

/-! Direct encoding inverses for every original arithmetic and quantified proof
constructor, including inference-invalid trees. Terms/formulas are recovered
by the independently checked full-language inverse. Fuel is discharged by the
public wrappers. Computational definitions and numeric code values are unchanged. -/
namespace Concise.WitnessRoundtripDraft
open Drk.Logicality.NativeArithmetic Concise.RoundtripReductionDraft

theorem decodeAProofFuel_encode (p : AProof) (fuel : Nat) (h : encodeAProof p < fuel) :
    ConstructiveCodecs.decodeAProofFuel fuel (encodeAProof p) = some p := by
  induction p generalizing fuel with
  | refl a =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      change ConstructiveCodecs.decodeAProofFuel (fuel+1) (8*encodeATerm a+0) = some (AProof.refl a)
      rw [ConstructiveCodecs.decodeAProofFuel, tagged_mod 8 _ 0 (by decide),
        if_pos rfl,
        tagged_div 8 _ 0 (by decide) (by decide), decodeATerm_encode]
      rfl
  | closed e =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      rw [encodeAProof, ConstructiveCodecs.decodeAProofFuel, tagged_mod 8 _ 1 (by decide),
        if_neg (by decide), if_pos rfl,
        tagged_div 8 _ 1 (by decide) (by decide), decodeEquation_encode]
      rfl
  | symm p ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hp : encodeAProof p < fuel := code_child_lt (Nat.le_refl _) (by decide : 0<8) (by decide : 0<2) h
      rw [encodeAProof, ConstructiveCodecs.decodeAProofFuel, tagged_mod 8 _ 2 (by decide),
        if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 8 _ 2 (by decide) (by decide), ih fuel hp]
      rfl
  | trans p q ihp ihq =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hp : encodeAProof p < fuel := code_child_lt (pair_left_le _ _) (by decide : 0<8) (by decide : 0<3) h
      have hq : encodeAProof q < fuel := code_child_lt (pair_right_le _ _) (by decide : 0<8) (by decide : 0<3) h
      rw [encodeAProof, ConstructiveCodecs.decodeAProofFuel, tagged_mod 8 _ 3 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 8 _ 3 (by decide) (by decide), unpair_pair, ihp fuel hp]
      change (ConstructiveCodecs.decodeAProofFuel fuel (encodeAProof q)).bind (fun q => some (AProof.trans p q)) = some (AProof.trans p q)
      rw [ihq fuel hq]
      rfl
  | plus p q ihp ihq =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hp : encodeAProof p < fuel := code_child_lt (pair_left_le _ _) (by decide : 0<8) (by decide : 0<4) h
      have hq : encodeAProof q < fuel := code_child_lt (pair_right_le _ _) (by decide : 0<8) (by decide : 0<4) h
      rw [encodeAProof, ConstructiveCodecs.decodeAProofFuel, tagged_mod 8 _ 4 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 8 _ 4 (by decide) (by decide), unpair_pair, ihp fuel hp]
      change (ConstructiveCodecs.decodeAProofFuel fuel (encodeAProof q)).bind (fun q => some (AProof.plus p q)) = some (AProof.plus p q)
      rw [ihq fuel hq]
      rfl
  | times p q ihp ihq =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hp : encodeAProof p < fuel := code_child_lt (pair_left_le _ _) (by decide : 0<8) (by decide : 0<5) h
      have hq : encodeAProof q < fuel := code_child_lt (pair_right_le _ _) (by decide : 0<8) (by decide : 0<5) h
      rw [encodeAProof, ConstructiveCodecs.decodeAProofFuel, tagged_mod 8 _ 5 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 8 _ 5 (by decide) (by decide), unpair_pair, ihp fuel hp]
      change (ConstructiveCodecs.decodeAProofFuel fuel (encodeAProof q)).bind (fun q => some (AProof.times p q)) = some (AProof.times p q)
      rw [ihq fuel hq]
      rfl
  | inst i a p ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hp : encodeAProof p < fuel := code_child_lt
        (Nat.le_trans (pair_right_le _ _) (pair_right_le _ _)) (by decide : 0<8) (by decide : 0<6) h
      rw [encodeAProof, ConstructiveCodecs.decodeAProofFuel, tagged_mod 8 _ 6 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 8 _ 6 (by decide) (by decide), unpair_pair, unpair_pair, decodeATerm_encode]
      change (ConstructiveCodecs.decodeAProofFuel fuel (encodeAProof p)).bind (fun p => some (AProof.inst i a p)) = some (AProof.inst i a p)
      rw [ih fuel hp]
      rfl
  | addComm a b =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      rw [encodeAProof, ConstructiveCodecs.decodeAProofFuel, tagged_mod 8 _ 7 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 8 _ 7 (by decide) (by decide), decodeEquation_encode]
      rfl

theorem decodeAProof_encode (p : AProof) :
    ConstructiveCodecs.decodeAProof (encodeAProof p) = some p :=
  decodeAProofFuel_encode p _ (Nat.lt_succ_self _)

theorem decodeNProofFuel_encode (p : NProof) (fuel : Nat) (h : encodeNProof p < fuel) :
    ConstructiveCodecs.decodeNProofFuel fuel (encodeNProof p) = some p := by
  induction p generalizing fuel with
  | eq p =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      change ConstructiveCodecs.decodeNProofFuel (fuel+1) (7*encodeAProof p+0) = some (NProof.eq p)
      rw [ConstructiveCodecs.decodeNProofFuel, tagged_mod 7 _ 0 (by decide),
        if_pos rfl,
        tagged_div 7 _ 0 (by decide) (by decide), decodeAProof_encode]
      rfl
  | neqClosed a b =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      rw [encodeNProof, ConstructiveCodecs.decodeNProofFuel, tagged_mod 7 _ 1 (by decide),
        if_neg (by decide), if_pos rfl,
        tagged_div 7 _ 1 (by decide) (by decide), decodeEquation_encode]
      rfl
  | conj p q ihp ihq =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hp : encodeNProof p < fuel := code_child_lt (pair_left_le _ _) (by decide : 0<7) (by decide : 0<2) h
      have hq : encodeNProof q < fuel := code_child_lt (pair_right_le _ _) (by decide : 0<7) (by decide : 0<2) h
      rw [encodeNProof, ConstructiveCodecs.decodeNProofFuel, tagged_mod 7 _ 2 (by decide),
        if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 7 _ 2 (by decide) (by decide), unpair_pair, ihp fuel hp]
      change (ConstructiveCodecs.decodeNProofFuel fuel (encodeNProof q)).bind (fun q => some (NProof.conj p q)) = some (NProof.conj p q)
      rw [ihq fuel hq]
      rfl
  | disjLeft p ψ ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hp : encodeNProof p < fuel := code_child_lt (pair_left_le _ _) (by decide : 0<7) (by decide : 0<3) h
      rw [encodeNProof, ConstructiveCodecs.decodeNProofFuel, tagged_mod 7 _ 3 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 7 _ 3 (by decide) (by decide), unpair_pair, ih fuel hp]
      change (ConstructiveCodecs.decodeNFormula (encodeNFormula ψ)).bind (fun ψ => some (NProof.disjLeft p ψ)) = some (NProof.disjLeft p ψ)
      rw [decodeNFormula_encode]
      rfl
  | disjRight φ q ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hq : encodeNProof q < fuel := code_child_lt (pair_right_le _ _) (by decide : 0<7) (by decide : 0<4) h
      rw [encodeNProof, ConstructiveCodecs.decodeNProofFuel, tagged_mod 7 _ 4 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 7 _ 4 (by decide) (by decide), unpair_pair, decodeNFormula_encode]
      change (ConstructiveCodecs.decodeNProofFuel fuel (encodeNProof q)).bind (fun q => some (NProof.disjRight φ q)) = some (NProof.disjRight φ q)
      rw [ih fuel hq]
      rfl
  | existsIntro i n body p ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hp : encodeNProof p < fuel := code_child_lt
        (Nat.le_trans (pair_right_le _ _) (Nat.le_trans (pair_right_le _ _) (pair_right_le _ _)))
        (by decide : 0<7) (by decide : 0<5) h
      rw [encodeNProof, ConstructiveCodecs.decodeNProofFuel, tagged_mod 7 _ 5 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 7 _ 5 (by decide) (by decide), unpair_pair, unpair_pair, unpair_pair, decodeNFormula_encode]
      change (ConstructiveCodecs.decodeNProofFuel fuel (encodeNProof p)).bind (fun p => some (NProof.existsIntro i n body p)) = some (NProof.existsIntro i n body p)
      rw [ih fuel hp]
      rfl
  | allIntro i p ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hp : encodeNProof p < fuel := code_child_lt (pair_right_le _ _) (by decide : 0<7) (by decide : 0<6) h
      rw [encodeNProof, ConstructiveCodecs.decodeNProofFuel, tagged_mod 7 _ 6 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 7 _ 6 (by decide) (by decide), unpair_pair, ih fuel hp]
      rfl

theorem decodeNProof_encode (p : NProof) :
    ConstructiveCodecs.decodeNProof (encodeNProof p) = some p :=
  decodeNProofFuel_encode p _ (Nat.lt_succ_self _)

end Concise.WitnessRoundtripDraft
