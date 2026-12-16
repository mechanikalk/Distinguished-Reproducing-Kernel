import ReturnComplexMargin

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

def cs_cube (Q : X → X → Prop) (e f o : X) (α : (X → Prop) × (X → Prop)) := cs_mul Q e f o (cs_mul Q e f o α α) α

def cs_weight (Q : X → X → Prop) (e f o : X) (α : (X → Prop) × (X → Prop)) := cs_cube Q e f o (cs_add Q e f (cs_one Q e f o) α)

/-- One scale relation. The compact reading fixes the input at one.
    The reciprocal reading reverses the displacement and fixes the output at one. -/
def cs_step (Q : X → X → Prop) (e f o : X) (α β γ : (X → Prop) × (X → Prop)) :=
  cs_eq (cs_mul Q e f o (cs_weight Q e f o α) β) γ

theorem cs_cube_state (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_state Q e f (cs_cube Q e f o α) :=
  cs_mul_state h s nh (cs_mul_state h s nh u u) u

theorem cs_cube_congr (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (a : cs_eq α β) :
    cs_eq (cs_cube Q e f o α) (cs_cube Q e f o β) :=
  cs_mul_congr h s nh (cs_mul_state h s nh u u) u (cs_mul_congr h s nh u u a a) a

theorem cs_cube_product (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) :
    cs_eq (cs_mul Q e f o (cs_cube Q e f o α) (cs_cube Q e f o β)) (cs_cube Q e f o (cs_mul Q e f o α β)) := by
  have uv := cs_mul_state h s nh u v
  have uu := cs_mul_state h s nh u u
  have vv := cs_mul_state h s nh v v
  exact cs_trans (cs_shuffle h s nh uu u vv v)
    (cs_mul_congr h s nh (cs_mul_state h s nh uu vv) uv (cs_shuffle h s nh u u v v) cs_refl)

theorem cs_cube_one (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) : cs_eq (cs_cube Q e f o (cs_one Q e f o)) (cs_one Q e f o) :=
  cs_trans (cs_unit h s nh (cs_mul_state h s nh (cs_one_state s) (cs_one_state s)))
    (cs_unit h s nh (cs_one_state s))

theorem cs_cube_live (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (a : pm_live Q e o (cs_norm Q e f o α)) :
    pm_live Q e o (cs_norm Q e f o (cs_cube Q e f o α)) := by
  obtain ⟨β,v,inv,_⟩ := (cs_inverse h s nh u).mp a
  exact cs_inverse_live h s nh (cs_cube_state h s nh u) (cs_cube_state h s nh v)
    (cs_trans (cs_cube_product h s nh u v)
      (cs_trans (cs_cube_congr h s nh (cs_mul_state h s nh u v) inv) (cs_cube_one h s nh)))

theorem cs_weight_state (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_state Q e f (cs_weight Q e f o α) :=
  cs_cube_state h s nh (cs_add_state s (cs_one_state s) u)

theorem cs_forward_iff (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) :
    cs_step Q e f o α (cs_one Q e f o) δ ↔ cs_eq (cs_weight Q e f o α) δ := by
  have eq := cs_unit h s nh (cs_weight_state h s nh u)
  exact ⟨cs_trans (cs_symm eq),cs_trans eq⟩

/-- Knowing the unit section determines the action on every input. -/
theorem cs_step_section (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) :
    cs_step Q e f o α β γ ↔ ∃ δ, cs_step Q e f o α (cs_one Q e f o) δ ∧ cs_eq (cs_mul Q e f o δ β) γ := by
  have a := cs_forward_iff (δ:=cs_weight Q e f o α) h s nh u
  refine ⟨fun j => ⟨_,a.mpr cs_refl,j⟩,?_⟩
  rintro ⟨δ,j,k⟩
  exact cs_trans (cs_mul_congr h s nh (cs_weight_state h s nh u) v
    ((cs_forward_iff h s nh u).mp j) cs_refl) k

#print axioms cs_cube
#print axioms cs_weight
#print axioms cs_step
#print axioms cs_cube_state
#print axioms cs_cube_congr
#print axioms cs_cube_product
#print axioms cs_cube_one
#print axioms cs_cube_live
#print axioms cs_weight_state
#print axioms cs_forward_iff
#print axioms cs_step_section
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
