import ReturnExposureSample
import ReturnExposureRoots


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

/-- Only one reference pair is tested. Only updates from the same
    reference column on the reference line, away from incidence. -/
def ev_column_test (Q : X → X → Prop) (e : X) :=
  ∃ b, (∀ z, Radial Q e z → ev_link Q e b z b → z=e) ∧
    ∀ x, Radial Q e x → ¬ Q x e → ev_fit Q (ev_relay Q x e) e b

theorem ev_column_of (h : ev_input Q e o) (localMatch : ev_local Q) : ev_column_test Q e := by
  obtain ⟨_,st⟩ := ev_forward h
  obtain ⟨b,cal⟩ := h.2.2.2
  have p := st.1.spine
  exact ⟨b,cal,fun x _ _ => localMatch _
    (ev_relay_pull p st.from_contact ((commute_abelian p).mp st.2.1) x e) e b⟩

/-- The update in the column at x with 1+x=a has scale a cubed.
    Dividing a matching scale by a recovers a root of a. -/
theorem ev_column_shared (h : ev_input Q e o) (test : ev_column_test Q e) :
    ev_shared Q := by
  obtain ⟨_,st⟩ := ev_forward h
  obtain ⟨b,cal,read⟩ := test
  have p := st.1.spine
  have anc := st.from_contact
  have ab : Abelian Q e _ := ev_commute p h.2.2.2
  apply ev_from_squares p ab
  intro a ra
  rcases p.split ra with ho|na
  · obtain rfl := p.pin ho
    exact ⟨_,p.times_zero_left ra⟩
  have op := Seed.moves p.incidence p.moves
  obtain ⟨x,sum⟩ := op.solve p.origin (.inl rfl) ra
  have up := (p.incidence.projective_plus p.moves _ _ _).mpr sum
  have good : ¬ Q x e := by
    intro hit
    obtain ⟨_,zero,opp⟩ := (anchor_edge p.incidence p.moves anc up.2.1).mp (p.symmetric hit)
    exact na ((op.single p.origin opp sum) ▸ zero)
  obtain ⟨_,aa⟩ := p.product ra ra
  obtain ⟨d,cube⟩ := p.product (product_axis aa) ra
  have mul := p.incidence.projective_times p.moves
  have obs : ev_kernel Q e x e d := (ev_formula h x e d).mpr
    ⟨a,⟨x,p.unit_pair up.2.1,up⟩,_,(mul _ _ _).mpr aa,(mul _ _ _).mpr cube⟩
  obtain ⟨_,root⟩ := ev_sample p ab cal (ev_relay_pull p anc ab x e) obs
    (read x up.2.1 good)
  exact cl_divide p ab ra na aa cube root

theorem ev_column_iff (h : ev_input Q e o) : ev_column_test Q e ↔ ev_shared Q :=
  ⟨ev_column_shared h, fun t => ev_column_of h (ev_local_of t)⟩

/-- Agreement at separately chosen pairs forces one common dilation
    for the whole action. No scale has to be chosen uniformly over actions. -/
theorem ev_uniform_iff (site : ev_site Q e o) (pin : ev_unit Q e) :
    ev_local Q ↔ ev_shared Q := by
  refine ⟨fun m => ?_,ev_local_of⟩
  have h := ev_recover site pin (ev_local_focus m)
  exact ev_column_shared h (ev_column_of h m)

#print axioms ev_column_test
#print axioms ev_column_of
#print axioms ev_column_shared
#print axioms ev_column_iff
#print axioms ev_uniform_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
