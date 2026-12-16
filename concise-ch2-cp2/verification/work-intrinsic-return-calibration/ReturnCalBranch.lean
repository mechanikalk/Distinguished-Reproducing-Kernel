import ReturnCalReturn
import ReturnCalTwo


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

/-- Avoiding just one previous point has exactly the strength of
    existence of the response, at every endpoint other than the origin. -/
theorem ca_one (r : ReturnsAt K e f o) (nx : x≠o) :
    (∀ z, ∃ y t, ca_leg K o x y t ∧ y≠z) ↔ ∃ w, Temperature.Response K e f x 3 2 w := by
  refine ⟨?_,ca_two r nx⟩
  intro h
  obtain ⟨_,_,leg,_⟩ := h x
  exact ca_heat r leg

/-- It suffices to test branching at the unit alone, once every
    endpoint admits a reading. This is equivalent to the operator test. -/
theorem ca_branch (r : ReturnsAt K e f o) (all : ∀ x, ∃ y t, ca_leg K o x y t) :
    (ca_sentence K ↔ ct_pair r.spine) ∧
    (ca_sentence K ↔ ∃ x y z t, ca_leg K o e x t ∧ ca_leg K o e y t ∧
      ca_leg K o e z t ∧ x≠y ∧ y≠z ∧ z≠x) := by
  have heat := fun x => (ca_point r x).mp (all x)
  have cycle := (((ca_iff r).trans (cl_iff r)).trans (script_sign_history_iff r)).trans
    (positive_cycle_iff r)
  refine ⟨cycle.trans (Iff.trans ⟨And.left,fun h => ⟨h,heat⟩⟩ (ct_cycle r)),?_,?_⟩
  · intro h
    have ne : e≠o := fun he => r.spine.unit (he.symm ▸ r.spine.origin)
    have ext := (ca_test r).mp h e
    obtain ⟨x,t,hx,_⟩ := ext o o ne
    obtain ⟨y,u,hy,yx,_⟩ := ext x x ne
    obtain ⟨z,v,hz,zx,zy⟩ := ext x y ne
    obtain rfl := ca_unique r hx hy
    obtain rfl := ca_unique r hx hz
    exact ⟨x,y,z,_,hx,hy,hz,Ne.symm yx,Ne.symm zy,zx⟩
  rintro ⟨x,y,z,t,hx,hy,hz,xy,yz,zx⟩
  exact (ca_iff r).mpr ((ca_law r).mpr ⟨fun u _ => heat u,
    ca_three r hx.1 hx.2.1 hy.1 hy.2.1 hz.1 hz.2.1 xy yz zx⟩)

/-- In the remaining case exactly two rows occur at the unit.
    Use row decidability, without an equality principle on hidden names. -/
theorem ca_exact_two (r : ReturnsAt K e f o) (all : ∀ x, ∃ y t, ca_leg K o x y t)
    (no : ¬ ca_sentence K) :
    ∃ x y t, ca_leg K o e x t ∧ ca_leg K o e y t ∧ ¬ SameRow (Links K) x y ∧
      ∀ z u, ca_leg K o e z u → u=t ∧ (SameRow (Links K) z x ∨ SameRow (Links K) z y) := by
  have ne : e≠o := fun he => r.spine.unit (he.symm ▸ r.spine.origin)
  obtain ⟨x,t,hx⟩ := all e
  obtain ⟨y,u,hy,yx⟩ := ca_two r ne (ca_heat r hx) x
  obtain rfl := ca_unique r hx hy
  refine ⟨_,_,_,hx,hy,fun row => r.thin row (Ne.symm yx),?_⟩
  intro z u hz
  obtain rfl := ca_unique r hx hz
  refine ⟨rfl,?_⟩
  rcases mi_surj_row_dec r.spine z x with g|ng
  · exact .inl g
  rcases mi_surj_row_dec r.spine z y with h|nh
  · exact .inr h
  exact (no ((ca_branch r all).2.mpr ⟨_,_,_,_,hx,hy,hz,Ne.symm yx,
    fun eq => nh (by subst z; exact fun _ => Iff.rfl),
    fun eq => ng (by subst z; exact fun _ => Iff.rfl)⟩)).elim

#print axioms ca_one
#print axioms ca_branch
#print axioms ca_exact_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
