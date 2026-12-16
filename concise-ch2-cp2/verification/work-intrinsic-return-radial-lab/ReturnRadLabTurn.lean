import ReturnRadLabShift


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}

/-- With the origin recovered, two tests place every row. A row
silent at both directions agrees with the origin. -/
theorem rad_turn (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (zero : Origin Q o) (axis : pj_axis Q e o)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (pin : ∀ z, sx_quiet Q f z → Q z e → z=u) :
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y := by
  have ne : e≠o := fun eq => ex_live_e sym step (eq.symm ▸ zero)
  have src (x : X) (xe : Q x e) :
      ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨a,A,r,xa,ea⟩ := loc _ xe
    have away : a≠o := fun eq => (r.origin xa).mpr (eq.symm ▸ zero) e xe
    exact ⟨a,A,r,xa,((axis a (co_radial axis ne ea)).resolve_left away).1⟩
  have back := lc_transverse sym axis zero q d fe
  have nf : ¬ Origin Q f := fun z => ex_live_e sym step ((d.origin fe).mp z)
  have fo : sx_quiet Q f o := fun t _ => zero t
  have ident : Bridge Q Q Eq := ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
    by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  intro y
  rcases lc_detect sym step src axis zero d fe (sc_refl Q) rfl y with yes|fy
  · exact yes
  rcases lc_detect sym step src axis zero ident (show e=e from rfl) (sc_refl Q) rfl y with yes|ey
  · exact yes
  have yo := rad_quiet_row sym step q nf fo back pin ey fy (fun t _ => zero t) fo
  exact ⟨y,Eq,ident,rfl,o,zero_axis zero,fun t => (yo t).symm⟩

#print axioms rad_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
