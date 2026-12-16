import Concise.ConstructiveFormulaRoundtrip
import Concise.ConstructiveTraceEncoder
import Concise.ConstructiveSoundness

/-! Direct encoded-tree interfaces for every original arithmetic, quantified
and Trace proof constructor and every finite child list. The numerical formats
and executable definitions are unchanged, including inference-invalid inputs.
The structural acceptance interface is separate from the two preserved legacy
compatibility statements, whose types retain the old checker dependencies. -/
namespace Concise.ConstructiveWitness
open Drk.Logicality.NativeArithmetic Concise.ConstructiveRoundtrip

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

open Drk.Logicality.NativeArithmetic Concise.ConstructiveRoundtrip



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


/-- Preserve the original full-inference interface without narrowing inputs.
The old inference implementation remains in this compatibility statement. -/
theorem accepted_encoded (p : TraceProof) (φ : NFormula) :
    ConstructiveCodecs.checkTraceProofCode (ConstructiveEncoders.encodeTraceProof p)
      (encodeNFormula φ) = true ↔ inferTraceProof p = some φ :=
  (accepted_encoded_structural p φ).trans
    ⟨fun h => (ConstructiveTraceChecker.infer_eq p).symm.trans h,
      fun h => (ConstructiveTraceChecker.infer_eq p).trans h⟩

/-- Exact legacy raw acceptance, retained as a separate compatibility layer. -/
theorem legacy_accepts_encoded (p : TraceProof) (φ : NFormula) :
    checkTraceProofCode (ConstructiveEncoders.encodeTraceProof p) (encodeNFormula φ) = true ↔
      inferTraceProof p = some φ :=
  ⟨fun h => (accepted_encoded p φ).1
      ((ConstructiveCodecs.checkTraceProofCode_eq _ _).trans h),
    fun h => (ConstructiveCodecs.checkTraceProofCode_eq _ _).symm.trans
      ((accepted_encoded p φ).2 h)⟩

end Concise.ConstructiveWitness
