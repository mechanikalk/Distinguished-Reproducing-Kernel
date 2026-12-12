import ProofRoundtrip
import Concise.ConstructiveTraceEncoder
import Concise.ConstructiveSoundness

/-! Direct inverse for all original Trace trees and arbitrary child lists.
All seven constructors and the exact zero/cons list encoding are retained,
including malformed inference payloads, equal bound registers and arbitrary
child lengths. This file proves parsing, never assumes accepted inference. -/
namespace Concise.WitnessRoundtripDraft
open Drk.Logicality.NativeArithmetic Concise.RoundtripReductionDraft



theorem decodeTraceProofFuel_encode (p : TraceProof) : ∀ fuel : Nat,
    Concise.ConstructiveEncoders.encodeTraceProof p < fuel → Concise.ConstructiveCodecs.decodeTraceProofFuel fuel (Concise.ConstructiveEncoders.encodeTraceProof p) = some p := by
  refine TraceProof.rec
    (motive_1 := fun p => ∀ fuel, Concise.ConstructiveEncoders.encodeTraceProof p < fuel →
      Concise.ConstructiveCodecs.decodeTraceProofFuel fuel (Concise.ConstructiveEncoders.encodeTraceProof p) = some p)
    (motive_2 := fun ps => ∀ fuel, Concise.ConstructiveEncoders.encodeTraceChildren ps < fuel →
      Concise.ConstructiveCodecs.decodeTraceChildrenFuel fuel (Concise.ConstructiveEncoders.encodeTraceChildren ps) = some ps)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p
  · intro q fuel h
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      change Concise.ConstructiveCodecs.decodeTraceProofFuel (fuel+1) (7*encodeNProof q+0) = some (.base q)
      rw [Concise.ConstructiveCodecs.decodeTraceProofFuel, tagged_mod 7 _ 0 (by decide),
        if_pos rfl,
        tagged_div 7 _ 0 (by decide) (by decide), decodeNProof_encode]
      rfl
  · intro k a b fuel h
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      rw [Concise.ConstructiveEncoders.encode_closed, Concise.ConstructiveCodecs.decodeTraceProofFuel, tagged_mod 7 _ 1 (by decide),
        if_neg (by decide), if_pos rfl,
        tagged_div 7 _ 1 (by decide) (by decide), unpair_pair, decodeEquation_encode]
      rfl
  · intro q r hq hr fuel h
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hq' : Concise.ConstructiveEncoders.encodeTraceProof q < fuel := code_child_lt (pair_left_le _ _) (by decide : 0<7) (by decide : 0<2) h
      have hr' : Concise.ConstructiveEncoders.encodeTraceProof r < fuel := code_child_lt (pair_right_le _ _) (by decide : 0<7) (by decide : 0<2) h
      rw [Concise.ConstructiveEncoders.encode_conj, Concise.ConstructiveCodecs.decodeTraceProofFuel, tagged_mod 7 _ 2 (by decide),
        if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 7 _ 2 (by decide) (by decide), unpair_pair, hq fuel hq']
      change (Concise.ConstructiveCodecs.decodeTraceProofFuel fuel (Concise.ConstructiveEncoders.encodeTraceProof r)).bind (fun r => some (TraceProof.conj q r)) = some (TraceProof.conj q r)
      rw [hr fuel hr']
      rfl
  · intro q ψ hq fuel h
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hq' : Concise.ConstructiveEncoders.encodeTraceProof q < fuel := code_child_lt (pair_left_le _ _) (by decide : 0<7) (by decide : 0<3) h
      rw [Concise.ConstructiveEncoders.encode_left, Concise.ConstructiveCodecs.decodeTraceProofFuel, tagged_mod 7 _ 3 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 7 _ 3 (by decide) (by decide), unpair_pair, hq fuel hq']
      change (Concise.ConstructiveCodecs.decodeNFormula (encodeNFormula ψ)).bind (fun ψ => some (TraceProof.disjLeft q ψ)) = some (TraceProof.disjLeft q ψ)
      rw [decodeNFormula_encode]
      rfl
  · intro φ q hq fuel h
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hq' : Concise.ConstructiveEncoders.encodeTraceProof q < fuel := code_child_lt (pair_right_le _ _) (by decide : 0<7) (by decide : 0<4) h
      rw [Concise.ConstructiveEncoders.encode_right, Concise.ConstructiveCodecs.decodeTraceProofFuel, tagged_mod 7 _ 4 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 7 _ 4 (by decide) (by decide), unpair_pair, decodeNFormula_encode]
      change (Concise.ConstructiveCodecs.decodeTraceProofFuel fuel (Concise.ConstructiveEncoders.encodeTraceProof q)).bind (fun q => some (TraceProof.disjRight φ q)) = some (TraceProof.disjRight φ q)
      rw [hq fuel hq']
      rfl
  · intro i n body q hq fuel h
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hq' : Concise.ConstructiveEncoders.encodeTraceProof q < fuel := code_child_lt
        (Nat.le_trans (pair_right_le _ _) (Nat.le_trans (pair_right_le _ _) (pair_right_le _ _)))
        (by decide : 0<7) (by decide : 0<5) h
      rw [Concise.ConstructiveEncoders.encode_exists, Concise.ConstructiveCodecs.decodeTraceProofFuel, tagged_mod 7 _ 5 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 7 _ 5 (by decide) (by decide), unpair_pair, unpair_pair, unpair_pair, decodeNFormula_encode]
      change (Concise.ConstructiveCodecs.decodeTraceProofFuel fuel (Concise.ConstructiveEncoders.encodeTraceProof q)).bind (fun q => some (TraceProof.existsIntro i n body q)) = some (TraceProof.existsIntro i n body q)
      rw [hq fuel hq']
      rfl
  · intro i k bound row ps hps fuel h
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hps' : Concise.ConstructiveEncoders.encodeTraceChildren ps < fuel := code_child_lt
        (Nat.le_trans (pair_right_le _ _) (Nat.le_trans (pair_right_le _ _)
          (Nat.le_trans (pair_right_le _ _) (pair_right_le _ _))))
        (by decide : 0<7) (by decide : 0<6) h
      rw [Concise.ConstructiveEncoders.encode_bounded, Concise.ConstructiveCodecs.decodeTraceProofFuel, tagged_mod 7 _ 6 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 7 _ 6 (by decide) (by decide), unpair_pair, unpair_pair, unpair_pair, unpair_pair, decodeATerm_encode]
      change (Concise.ConstructiveCodecs.decodeNFormula (encodeNFormula row)).bind (fun row =>
        (Concise.ConstructiveCodecs.decodeTraceChildrenFuel fuel (Concise.ConstructiveEncoders.encodeTraceChildren ps)).bind (fun ps =>
          some (TraceProof.bounded i k bound row ps))) = some (TraceProof.bounded i k bound row ps)
      rw [decodeNFormula_encode]
      change (Concise.ConstructiveCodecs.decodeTraceChildrenFuel fuel (Concise.ConstructiveEncoders.encodeTraceChildren ps)).bind (fun ps =>
        some (TraceProof.bounded i k bound row ps)) = some (TraceProof.bounded i k bound row ps)
      rw [hps fuel hps']
      rfl
  · intro fuel h
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel => rfl
  · intro q qs hq hqs fuel h
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hp : Nat.pair (Concise.ConstructiveEncoders.encodeTraceProof q) (Concise.ConstructiveEncoders.encodeTraceChildren qs) < fuel :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt_succ h)
      have hq' := Nat.lt_of_le_of_lt (pair_left_le _ _) hp
      have hqs' := Nat.lt_of_le_of_lt (pair_right_le _ _) hp
      have hn : Nat.pair (Concise.ConstructiveEncoders.encodeTraceProof q)
          (Concise.ConstructiveEncoders.encodeTraceChildren qs) + 1 ≠ 0 := fun h0 => Nat.noConfusion h0
      rw [Concise.ConstructiveEncoders.children_cons, Concise.ConstructiveCodecs.decodeTraceChildrenFuel, if_neg hn, sub_added_right,
        unpair_pair, hq fuel hq']
      change (Concise.ConstructiveCodecs.decodeTraceChildrenFuel fuel (Concise.ConstructiveEncoders.encodeTraceChildren qs)).bind
        (fun qs => some (q :: qs)) = some (q :: qs)
      rw [hqs fuel hqs']
      rfl

theorem decodeTraceChildrenFuel_encode (ps : List TraceProof) : ∀ fuel : Nat,
    Concise.ConstructiveEncoders.encodeTraceChildren ps < fuel → Concise.ConstructiveCodecs.decodeTraceChildrenFuel fuel (Concise.ConstructiveEncoders.encodeTraceChildren ps) = some ps := by
  induction ps with
  | nil =>
    intro fuel h
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel => rfl
  | cons q qs ih =>
    intro fuel h
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hp : Nat.pair (Concise.ConstructiveEncoders.encodeTraceProof q) (Concise.ConstructiveEncoders.encodeTraceChildren qs) < fuel :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt_succ h)
      have hq' := Nat.lt_of_le_of_lt (pair_left_le _ _) hp
      have hqs' := Nat.lt_of_le_of_lt (pair_right_le _ _) hp
      have hn : Nat.pair (Concise.ConstructiveEncoders.encodeTraceProof q)
          (Concise.ConstructiveEncoders.encodeTraceChildren qs) + 1 ≠ 0 := fun h0 => Nat.noConfusion h0
      rw [Concise.ConstructiveEncoders.children_cons, Concise.ConstructiveCodecs.decodeTraceChildrenFuel, if_neg hn, sub_added_right,
        unpair_pair, decodeTraceProofFuel_encode q fuel hq']
      change (Concise.ConstructiveCodecs.decodeTraceChildrenFuel fuel (Concise.ConstructiveEncoders.encodeTraceChildren qs)).bind
        (fun qs => some (q :: qs)) = some (q :: qs)
      rw [ih fuel hqs']
      rfl

theorem decode_encoded (p : TraceProof) :
    Concise.ConstructiveCodecs.decodeTraceProof (Concise.ConstructiveEncoders.encodeTraceProof p) = some p :=
  decodeTraceProofFuel_encode p _ (Nat.lt_succ_self _)

theorem decode_children_encoded (ps : List TraceProof) :
    Concise.ConstructiveCodecs.decodeTraceChildren (Concise.ConstructiveEncoders.encodeTraceChildren ps) = some ps :=
  decodeTraceChildrenFuel_encode ps _ (Nat.lt_succ_self _)

/-- Exact Boolean equality, retaining every rejected tree/formula pair. -/
theorem check_encoded (p : TraceProof) (φ : NFormula) :
    Concise.ConstructiveCodecs.checkTraceProofCode (Concise.ConstructiveEncoders.encodeTraceProof p) (encodeNFormula φ) =
      ConstructiveTraceChecker.check p φ := by
  unfold Concise.ConstructiveCodecs.checkTraceProofCode
  rw [decode_encoded, decodeNFormula_encode]

/-- Structural inference interface. The existing old-inference compatibility
statement is retained separately in the canonical module; its type depends on
that old inference implementation. -/
theorem accepted_encoded_structural (p : TraceProof) (φ : NFormula) :
    Concise.ConstructiveCodecs.checkTraceProofCode (Concise.ConstructiveEncoders.encodeTraceProof p) (encodeNFormula φ) = true ↔
      ConstructiveTraceChecker.infer p = some φ :=
  ⟨fun h => (ConstructiveSoundness.accepted_iff_infer p φ).1 ((check_encoded p φ).symm.trans h),
    fun h => (check_encoded p φ).trans ((ConstructiveSoundness.accepted_iff_infer p φ).2 h)⟩

end Concise.WitnessRoundtripDraft
