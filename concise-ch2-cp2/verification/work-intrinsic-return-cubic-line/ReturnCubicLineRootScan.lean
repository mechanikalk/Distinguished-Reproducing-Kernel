import ReturnCubicLineData


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base
open Concise.FieldModel.Ordered

variable {F : Type} [Base F]

/-- Check an inclusive finite range, returning a witness or a proof
    that every tested candidate fails. -/
def cu_root_scan (P : Nat → Prop) (test : ∀ i, Decidable (P i)) :
    (m : Nat) → {i : Nat // P i} ⊕ PLift (∀ i, i ≤ m → ¬ P i) :=
  Nat.rec (motive := fun m => {i : Nat // P i} ⊕ PLift (∀ i, i ≤ m → ¬ P i))
    (match test 0 with
    | .isTrue ok => .inl ⟨0,ok⟩
    | .isFalse bad => .inr ⟨fun _ hi => (Nat.eq_zero_of_le_zero hi).symm ▸ bad⟩)
    (fun m prev =>
      match test (m+1) with
      | .isTrue ok => .inl ⟨m+1,ok⟩
      | .isFalse bad =>
        match prev with
        | .inl witness => .inl witness
        | .inr old => .inr ⟨fun i hi => (Nat.lt_or_eq_of_le hi).elim
          (fun lt => old.down i (Nat.le_of_lt_succ lt))
          (fun eq => eq.symm ▸ bad)⟩)

/-- Compare the three coordinates using the base equality test. -/
def cu_root_equal (x y : F × F × F) : Decidable (x = y) :=
  match Base.dec x.1 y.1 with
  | .isFalse h => .isFalse (fun e => h (congrArg Prod.fst e))
  | .isTrue a =>
    match Base.dec x.2.1 y.2.1 with
    | .isFalse h => .isFalse (fun e => h (congrArg (fun z => z.2.1) e))
    | .isTrue b =>
      match Base.dec x.2.2 y.2.2 with
      | .isFalse h => .isFalse (fun e => h (congrArg (fun z => z.2.2) e))
      | .isTrue c => .isTrue (Prod.ext a (Prod.ext b c))

/-- Coverage is the only property of the rational quartic search used below. -/
def cu_root_cover (c : F → F → F → Nat × (Nat → F)) : Prop :=
  ∀ A B C s, s*s*s*s + A*(s*s) + B*s + C = Base.zero →
    ∃ i, i ≤ (c A B C).1 ∧ (c A B C).2 i = s

#print axioms cu_root_scan
#print axioms cu_root_equal
#print axioms cu_root_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
