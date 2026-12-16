import ReturnPointObserve
import ReturnPointIncoming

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

variable {B : X → X → Prop}

/-- The observed contacts determine the shift, whereas the positive
    cycle condition depends only on the original relation and the turn. -/
def pt_conditions (Q : X → X → Prop) (e o f : X) (B D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pt_table Q B ∧ pt_shift Q B o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧
  (∀ x, (∃ t, Radial Q e t ∧ B x t) ∨ Q x e ∧
    (Radial Q e x ∨ ∃ t a V, Radial Q f t ∧ B x t ∧ Bridge Q Q V ∧ V x a ∧ Radial Q e a)) ∧
  pt_grid Q e o D

theorem pt_conditions_iff : pt_conditions Q e o f B D ↔ pt_observe Q e o f B D := by
  constructor
  · rintro ⟨sym,b,oe,q,d,fe,step,g⟩
    have test : ws_step Q e f (pt_shift Q B) := by
      intro x u xu
      rcases step x with ⟨t,r,xt⟩|⟨xe,rx|⟨t,a,V,r,xt,v,xa,ra⟩⟩
      · exact .inl ⟨t,r,(xu t).mp xt⟩
      · exact .inr ⟨xe,.inl rx⟩
      exact .inr ⟨xe,.inr ⟨t,a,V,r,(xu t).mp xt,v,xa,ra⟩⟩
    have base := wa_stage sym (pt_table_map b) oe (pt_grid_axis g) q d fe test
    exact ⟨sym,b,oe,q,d,fe,step,(pt_grid_equiv base).mp g⟩
  intro w
  have base := ls_base (pt_table_restore w)
  obtain ⟨sym,b,oe,q,d,fe,step,g⟩ := w
  exact ⟨sym,b,oe,q,d,fe,step,(pt_grid_equiv base).mpr g⟩

theorem pt_squares :
    Concise.ContactInput.squares Q ↔ ∃ e o B f D, pt_conditions Q e o f B D := by
  apply pt_observe_iff.trans
  exact ⟨fun ⟨e,o,B,f,D,w⟩ => ⟨e,o,B,f,D,pt_conditions_iff.mpr w⟩,
    fun ⟨e,o,B,f,D,w⟩ => ⟨e,o,B,f,D,pt_conditions_iff.mp w⟩⟩

/-- The measured table is recovered on every original pair of names. -/
theorem pt_readback (w : pt_conditions Q e o f B D) :
    ls_marked Q e o f (pt_shift Q B) D ∧
      Equivalent B (Chain (pt_shift Q B) Q) := by
  refine ⟨pt_table_restore (pt_conditions_iff.mp w),?_⟩
  intro x t
  obtain ⟨u,xu⟩ := w.2.1.1 x
  exact ⟨fun h => ⟨u,xu,(xu t).mp h⟩,fun ⟨_,xv,vt⟩ => (xv t).mpr vt⟩

#print axioms pt_conditions
#print axioms pt_conditions_iff
#print axioms pt_squares
#print axioms pt_readback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
