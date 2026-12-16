import ReturnExposureOutput
import ReturnExposureFixed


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

theorem ev_rebuilt (r : ReturnsAt K e f o) :
    ev_input (Links K) e o ∧ Agree K (ev_kernel (Links K) e) ∧
      (ev_law (Links K) e o ↔ cl_full K) := by
  obtain ⟨p,anc,ab,k⟩ := geometry r
  have st := start_iff.mpr ((commute_presents p).mpr ⟨anc,(commute_abelian p).mpr ab⟩)
  have h := ev_start.mpr (show ∃ i, Start (Links K) e i o from ⟨f,st⟩)
  have sm := (ev_lower h).trans ((pj_kernel_one r).trans (dr_iff r))
  have site := ev_single_iff.mpr h
  exact ⟨h,fun x y z => (k x y z).trans (ev_formula h x y z).symm,
    fun t => sm.mp (ev_full t).2,fun t => ⟨site.1,site.2.1,ev_local_of (sm.mpr t)⟩⟩

/-- A missing square root produces one concrete failed update, at
    the same point for every admissible calibration pair. -/
theorem ev_obstruction (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (miss : ¬ ∃ b, Times (Links K) e f b b a) :
    ∃ x, Radial (Links K) e x ∧ Plus (Links K) e f e x a ∧ ¬ Links K x e ∧
      ∀ b, (∀ z, Radial (Links K) e z → ev_link (Links K) e b z b → z=e) →
        ¬ ev_fit (Links K) (ev_relay (Links K) x e) e b := by
  obtain ⟨p,anc,ab,k⟩ := geometry r
  have na : ¬ Origin (Links K) a := by
    intro z
    obtain rfl := p.pin z
    exact miss ⟨_,p.times_zero_left ra⟩
  have op := Seed.moves p.incidence p.moves
  obtain ⟨x,sum⟩ := op.solve p.origin (.inl rfl) ra
  have up := (p.incidence.projective_plus p.moves _ _ _).mpr sum
  refine ⟨x,up.2.1,sum,?_,?_⟩
  · intro hit
    obtain ⟨_,zero,opp⟩ := (anchor_edge p.incidence p.moves anc up.2.1).mp (p.symmetric hit)
    exact na ((op.single p.origin opp sum) ▸ zero)
  intro b cal test
  obtain ⟨_,aa⟩ := p.product ra ra
  obtain ⟨d,cube⟩ := p.product (product_axis aa) ra
  have mul := p.incidence.projective_times p.moves
  have label := (ev_rebuilt r).2.1 x e d
  have obs := label.mp ((k x e d).mpr
    ⟨a,⟨x,p.unit_pair up.2.1,up⟩,_,(mul _ _ _).mpr aa,(mul _ _ _).mpr cube⟩)
  obtain ⟨_,root⟩ := ev_sample p ab cal (ev_relay_pull p anc ab x e) obs test
  exact miss (cl_divide p ab ra na aa cube root)

#print axioms ev_rebuilt
#print axioms ev_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
