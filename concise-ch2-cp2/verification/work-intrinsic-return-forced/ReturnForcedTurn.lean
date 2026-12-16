import ReturnForcedSwap
import ReturnForcedMotion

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


/-- Build a symmetry which exchanges two perpendicular rows and
    commutes with every scalar test. -/
theorem fj_turn (g : fj_base Q e o M) :
    ∃ a i D, Radial Q e a ∧ ¬ Origin Q a ∧ ¬ Origin Q i ∧ sx_quiet Q e i ∧
      sx_quiet Q a i ∧ rb_turn Q D ∧ D i a ∧ D a i ∧ ge_cross Q e D D := by
  obtain ⟨a,i,ra,na,ni,ei,ai,h⟩ := fj_normal g
  have u := fj_swap_turn g ra na ni ei ai h
  obtain ⟨D,d,w⟩ := rb_saturate g.1 u
  have ia := fj_swap_axis g a i
  obtain ⟨_,_,et⟩ := fj_positive g
  exact ⟨a,i,D,ra,na,ni,ei,ai,d,w _ _ ia,w _ _ (fj_swap_back g ia),ge_diag et d⟩

/-- The previously imposed transverse comparison follows from
    the ordinary turns, without any progress condition. -/
theorem fj_base_iff : fj_base Q e o M ↔ gr_base Q e o M := by
  constructor
  · intro g
    obtain ⟨a,i,D,ra,_,ni,ei,_,d,ia,_,c⟩ := fj_turn g
    exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,i,a,D,ni,ei,⟨d.1,d.2.1,d.2.2.1⟩,ia,
      ⟨_,ra,fun _ => Iff.rfl⟩,c⟩
  intro g
  exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,
    fun eq => ex_live_e g.1 g.2.1 ((uf_classify g e).1.mpr eq)⟩

/-- No specified turn or calibrated motion. The exceptional row
    only has to be movable in the geometry of projection agreement. -/
def fj_trial (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ ge_axis Q e o ∧
  (∀ x, ∃ a, Radial Q e a ∧ Same Q e x a) ∧
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧
  ∃ P x, Generation.Parallel Q P ∧ P o x ∧ ¬ SameRow Q o x

theorem fj_trial_iff : fj_trial Q e o ↔ ∃ M, gr_base Q e o M := by
  constructor
  · rintro ⟨sym,loc,proj,turn,move⟩
    obtain ⟨neq,M,p⟩ := fj_free_shift sym move loc proj turn
    exact ⟨M,fj_base_iff.mp ⟨sym,p,loc,turn,neq⟩⟩
  rintro ⟨M,g⟩
  exact ⟨g.1,g.2.2.1,fj_proj g,g.2.2.2.1,fj_displace g⟩

/-- No marked point is a parameter. -/
def fj_datum (Q : X → X → Prop) := ∃ e o, fj_trial Q e o

theorem fj_equiv : fj_datum Q ↔ po_datum Q :=
  exists_congr fun _ => exists_congr fun _ => fj_trial_iff

theorem fj_exist : fj_datum Q ↔ ∃ e K L, po_observe Q e K L :=
  fj_equiv.trans po_equivalence

#print axioms fj_turn
#print axioms fj_base_iff
#print axioms fj_trial
#print axioms fj_trial_iff
#print axioms fj_datum
#print axioms fj_equiv
#print axioms fj_exist
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
