import NativeProfileResults

/-! At each finite depth carry forward the justification of the
preceding enrichment. Take all depths at once as an additional
interpretation of each certificate. No witness function is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Numeral)
open Axis
variable {X : Type} {Q : X → X → Prop} {e f i x a b t o : X} {P : Nat → Prop} {n j : Nat}

def Justified (Q : X → X → Prop) (e f i : X) (P : Nat → Prop) :=
  Criterion Q e f i ∧ Preserves Q e f i P ∧
  (∀ x, Attach Q e f i P x ↔ Strengthened Q e f i x) ∧
  (∀ d, Models Q e f (Attach Q e f i P) d ↔ Models Q e f (Strengthened Q e f i) d) ∧
  ∀ t, Support Q e f t (Attach Q e f i P) ↔ Support Q e f t (Strengthened Q e f i)

theorem Preserves.justified (g : Preserves Q e f i P) : Justified Q e f i P :=
  ⟨criterion Q e f i,g,attach_iff g.read,attach_models g.read,
    fun _ => support_congr (attach_iff g.read)⟩

def Iterate (Q : X → X → Prop) (e f i : X) (P : Nat → Prop) : Nat → Nat → Prop
  | .zero => P
  | .succ k => fun n => Iterate Q e f i P k n ∧ Justified Q e f i (Iterate Q e f i P k)

def AllDepths (Q : X → X → Prop) (e f i : X) (P : Nat → Prop) (n : Nat) :=
  ∀ k, Iterate Q e f i P k n

theorem Preserves.iterate (g : Preserves Q e f i P) (k : Nat) :
    Preserves Q e f i (Iterate Q e f i P k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    exact (criterion Q e f i _).1.mpr (fun h n => ⟨ih.read h n,ih.justified⟩)

theorem depths_iff :
    Preserves Q e f i (AllDepths Q e f i P) ↔ Preserves Q e f i P :=
  ⟨fun d => (criterion Q e f i _).1.mpr (fun h n => d.read h n 0),
    fun g => (criterion Q e f i _).1.mpr (fun h n k => (g.iterate k).read h n)⟩

theorem AllDepths.read (all : AllDepths Q e f i P n) :
    P n ∧ ∀ k, Justified Q e f i (Iterate Q e f i P k) :=
  ⟨all 0,fun k => (all k.succ).2⟩

def Claims (Q : X → X → Prop) (e f i : X) := fun (_ : Nat) => Results Q e f i

def Checked (Q : X → X → Prop) (e f i : X) :=
  Attach Q e f i (AllDepths Q e f i (Claims Q e f i))

theorem checks (Q : X → X → Prop) (e f i : X) :
    Justified Q e f i (AllDepths Q e f i (Claims Q e f i)) :=
  (depths_iff.mpr ((criterion Q e f i _).1.mpr (fun h _ => results h))).justified

theorem checked_iff (x : X) : Checked Q e f i x ↔ Strengthened Q e f i x :=
  (checks Q e f i).2.2.1 x

theorem checked_original (frame : Axis.Frame Q e f i) (key : Numeral Q e f j x) (lt : j<20) :
    Checked Q e f i x ↔ readings Q e f i j :=
  (checked_iff x).trans (still_original frame key lt)

theorem read_back (key : Numeral Q e f (levels Q e f i n).count x)
    (out : Checked Q e f i x) :
    Returned Q e f i ∧ Results Q e f i ∧
      ∀ k, Justified Q e f i (Iterate Q e f i (Claims Q e f i) k) :=
  ⟨out.1.2 n key,(out.2 n key).read⟩

#print axioms Preserves.justified
#print axioms depths_iff
#print axioms checks
#print axioms checked_iff
#print axioms checked_original
#print axioms read_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile
