import NativeLookupRows
import NativeLookupSix

/-! Reinsert both the implications and their actual realization. Keep
the equivalence with the previous reading valid on arbitrary relations. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Numeral Origin)
variable {X : Type} {Q : X → X → Prop} {e f i a b x y k t o : X} {n j : Nat}

def ConditionalBook (Q : X → X → Prop) (e f i : X) :=
  ∃ t, Initial Q e f t ∧ ThreeBack Q e f i t

theorem conditional_iff : ConditionalBook Q e f i ↔ Pressure Q e f i := by
  constructor
  · rintro ⟨_,table,g⟩
    exact g.pressure table
  · intro g
    obtain ⟨t,table,_,_⟩ := initial_direct (from_pressure g)
    exact ⟨t,table,(pressure_rows g table).back⟩

theorem rows_iff_solution (table : Initial Q e f t) :
    RowEquation Q e f i t ↔ Solution Q e f i :=
  (rowEquation_iff table).trans solution_iff.symm

theorem six_iff_inputs (p : Pack Q e f (Before n) a) (le : 17 ≤ n) :
    Six Q e f i a ↔ ByLocation Q e f (Statement Q e f i) a :=
  (six_iff p le).trans (byLocation_pressure p le).symm

/-- The verification of the new recovery steps is unconditional. -/
structure Verification (Q : X → X → Prop) (e f i : X) : Prop where
  draw : ∀ n a, Pack Q e f (Before n) a → ∀ j, j < n →
    ∃ x k, Numeral Q e f j x ∧ Locate Q e f a k x
  positions : ∀ n a, Pack Q e f (Before n) a → 17 ≤ n →
    (Six Q e f i a ↔ ByLocation Q e f (Statement Q e f i) a)
  restore : ∀ n a, Pack Q e f (Before (levels Q e f i n).count) a →
    (Six Q e f i a ↔ Bare Q e f i ∧ Holds Q e f (Statement Q e f i) a)
  recognition : ∀ t, Initial Q e f t →
    (ThreeBack Q e f i t ↔ RowEquation Q e f i t) ∧
    (RowEquation Q e f i t ↔ Solution Q e f i)
  originals : ConditionalBook Q e f i ↔ Membership Q e f i

theorem verification (Q : X → X → Prop) (e f i : X) : Verification Q e f i :=
  ⟨fun _ _ p _ lt => visible p lt,fun _ _ p le => six_iff_inputs p le,
   fun _ _ p => recover_inputs p,fun _ table =>
     ⟨(threeBack_iff table).trans (rowEquation_iff table).symm,rows_iff_solution table⟩,
   conditional_iff.trans (solution_iff.symm.trans solution_projects)⟩

def Returned (Q : X → X → Prop) (e f i : X) :=
  Verification Q e f i ∧ ConditionalBook Q e f i ∧
  ∀ t, Initial Q e f t → RowEquation Q e f i t

theorem returned_iff : Returned Q e f i ↔ Pressure Q e f i :=
  ⟨fun g => conditional_iff.mp g.2.1,
    fun g => ⟨verification Q e f i,conditional_iff.mpr g,fun _ => pressure_rows g⟩⟩

def Strengthened (Q : X → X → Prop) (e f i x : X) :=
  Statement Q e f i x ∧
  ∀ n, Numeral Q e f (levels Q e f i n).count x → Returned Q e f i

/-- At a certificate address even the old reading includes its original
geometric condition. This direction does not assume a solution or a frame. -/
theorem strengthened_iff (x : X) : Strengthened Q e f i x ↔ Statement Q e f i x := by
  refine ⟨And.left,fun claim => ⟨claim,?_⟩⟩
  intro n key
  have earlier := (PointCheck.certificate_at n).mp (claim.read.2 _ key)
  exact returned_iff.mpr (pressure_iff.mpr earlier.1.original)

theorem same_support (t : X) :
    Support Q e f t (Strengthened Q e f i) ↔ Support Q e f t (Statement Q e f i) :=
  support_congr strengthened_iff

theorem still_original (h : Frame Q e f i) (key : Numeral Q e f j x) (lt : j < 20) :
    Strengthened Q e f i x ↔ readings Q e f i j :=
  (strengthened_iff x).trans (original_at h key lt)

theorem strengthened_values (g : ConditionalBook Q e f i) (x : X) :
    Strengthened Q e f i x ↔ Mark Q e f x :=
  (strengthened_iff x).trans ((solution_iff.mpr (conditional_iff.mp g)).values x)

theorem same_models (t : X) :
    Models Q e f (Strengthened Q e f i) t ↔ Models Q e f (Statement Q e f i) t :=
  ⟨fun g r a b hit c ins => (g r a b hit c (fun x p => (strengthened_iff x).mpr (ins x p))).1,
   fun g r a b hit c ins => (strengthened_iff b).mpr (g r a b hit c (fun x p => (ins x p).1))⟩

#print axioms conditional_iff
#print axioms rows_iff_solution
#print axioms verification
#print axioms returned_iff
#print axioms strengthened_iff
#print axioms same_support
#print axioms strengthened_values
#print axioms same_models
end Concise.NativeIncidenceDiagram.LocalBook.Axis
