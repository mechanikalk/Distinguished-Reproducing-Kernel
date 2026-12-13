import NativeProfileProbe

/-! A uniform test for putting the justifications of a recovery rule
back into its outputs. The extra proposition can vary with the stage.
The converse replays the existing scripts in order. A claim at stage n
is never used to justify its own input or any earlier input. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Numeral)
open Axis
variable {X : Type} {Q : X → X → Prop} {e f i x a b t o : X} {P : Nat → Prop} {n j : Nat}

def Attach (Q : X → X → Prop) (e f i : X) (P : Nat → Prop) (x : X) :=
  Strengthened Q e f i x ∧ ∀ n, Numeral Q e f (levels Q e f i n).count x → P n

def Preserves (Q : X → X → Prop) (e f i : X) (P : Nat → Prop) :=
  ∀ d, Models Q e f (Strengthened Q e f i) d → Models Q e f (Attach Q e f i P) d

theorem attach_iff (proof : Three Q e f i → ∀ n, P n) (x : X) :
    Attach Q e f i P x ↔ Strengthened Q e f i x :=
  ⟨And.left,fun claim => ⟨claim,fun n key =>
    proof (pressure_iff.mp (returned_iff.mp (claim.2 n key))) n⟩⟩

theorem attach_models (proof : Three Q e f i → ∀ n, P n) (d : X) :
    Models Q e f (Attach Q e f i P) d ↔ Models Q e f (Strengthened Q e f i) d :=
  ⟨fun g r a b hit c ins =>
      (g r a b hit c (fun x p => (attach_iff proof x).mpr (ins x p))).1,
    fun g r a b hit c ins => (attach_iff proof b).mpr (g r a b hit c (fun x p => (ins x p).1))⟩

theorem earlier_stage (frame : Axis.Frame Q e f i)
    (p : Pack Q e f (Before (levels Q e f i n).count) a)
    (hit : Hit Q e f x a) (key : Numeral Q e f (levels Q e f i j).count x) : j<n := by
  have lt := before_iff.mp ((hit_iff frame p key).mp hit)
  exact Nat.lt_of_not_ge (fun le => Nat.not_lt_of_ge (level_monotone Q e f i le) lt)

/-- For the reverse test use only the already accepted runs and the
validity of the enlarged interpretation for their manuals. -/
theorem Preserves.read (g : Preserves Q e f i P) (h : Three Q e f i) : ∀ n, P n := by
  have joint := pressure_iff.mpr h
  have frame := from_pressure joint
  obtain ⟨t,table,back⟩ := conditional_iff.mpr joint
  obtain ⟨o,_,steps⟩ := all_steps table back
  have next (n : Nat) (prior : ∀ j, j < n → P j) : P n := by
    obtain ⟨a,b,p,key,truth,_,⟨r,d,y,k,s,_,_,_,model,target,_,ok,_⟩,_⟩ := steps n
    have ins : Holds Q e f (Attach Q e f i P) a :=
      fun x hit => ⟨truth x hit,fun j k => prior j (earlier_stage frame p hit k)⟩
    exact (accepted_output frame (g d model) ins target ok).2 n key
  have all (n : Nat) : ∀ j, j < n → P j := by
    induction n with
    | zero => exact fun j lt => False.elim (Nat.not_lt_zero j lt)
    | succ n ih =>
      intro j lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with sm|rfl
      · exact ih j sm
      · exact next _ ih
  exact fun n => next n (all n)

/-- This criterion is itself a proposition eligible for insertion. -/
def Criterion (Q : X → X → Prop) (e f i : X) :=
  ∀ P : Nat → Prop,
    (Preserves Q e f i P ↔ (Three Q e f i → ∀ n, P n)) ∧
    (Preserves Q e f i P ↔ ∀ x, Attach Q e f i P x ↔ Strengthened Q e f i x)

theorem criterion (Q : X → X → Prop) (e f i : X) : Criterion Q e f i := by
  intro P
  refine ⟨⟨Preserves.read,fun proof d => (attach_models proof d).mpr⟩,
    ⟨fun g => attach_iff g.read,?_⟩⟩
  exact fun same d mdl r a b hit c ins =>
    (same b).mpr (mdl r a b hit c (fun x hx => (ins x hx).1))

theorem criterion_preserved (Q : X → X → Prop) (e f i : X) :
    Preserves Q e f i (fun _ => Criterion Q e f i) :=
  ((criterion Q e f i _).1).mpr (fun _ _ => criterion Q e f i)

#print axioms earlier_stage
#print axioms Preserves.read
#print axioms criterion
#print axioms criterion_preserved
end Concise.NativeIncidenceDiagram.LocalBook.Profile
