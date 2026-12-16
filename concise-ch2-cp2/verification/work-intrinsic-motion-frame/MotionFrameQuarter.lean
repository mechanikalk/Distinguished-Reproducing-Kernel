import MotionFrameHistory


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

theorem mf_trial (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ez : M e z) (zt : M z t) : pr_trial (Links K) e z t :=
  ⟨M,N,⟨m.1.1,m.1.2.1⟩,m.2.1,fun a b => r.source.paired_probes m a b,ez,zt⟩

/-- At a contact of e, the partner is forced to have the same
    action on every row. No equality of relations is needed. -/
theorem mf_both (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ez : M e z) (zt : M z t) (hit : Links K e t) :
    ∃ i : polar_code_carrier (Links K) e, i.val z ∧ ordered_phase r.spine i ∧
      ∀ x u, (M x u ∨ N x u) → ordered_geometry_action r.spine i x u := by
  obtain ⟨i,iz,ph,_⟩ := pr_trial_operators r (mf_trial r m ez zt) hit
  have sc := ordered_geometry_scale r.spine iz
  have left (x u) (a : M x u) :=
    (sc x u).mpr ((script_sign_linked_read r m ez).2.2 x u a)
  have tr := ordered_geometry_phase_motion r ph
  refine ⟨i,iz,ph,?_⟩
  rintro y v (l|n)
  · exact left _ _ l
  obtain ⟨u,yu⟩ := tr.1 y
  have row : SameRow (Links K) u v := by
    intro w
    obtain ⟨x,xw⟩ := m.1.2.1 w
    exact ((Transport.links tr).edge yu (left _ _ xw)).symm.trans (m.swap.link n xw)
  exact (sc y v).mpr (script_sign_close_scale ((sc y u).mp yu) row)

theorem mf_action (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    {i : polar_code_carrier (Links K) e} (ph : ordered_phase r.spine i)
    (lift : ∀ x u, (M x u ∨ N x u) → ordered_geometry_action r.spine i x u) :
    CentralMotion K (fun x y => M x y ∨ N x y) := by
  have central := (ordered_geometry_phase_turn r ph).1
  refine ⟨⟨?_,?_,fun a b => central.1.2.2 (lift _ _ a) (lift _ _ b)⟩,?_⟩
  · intro x
    obtain ⟨y,h⟩ := m.1.1 x
    exact ⟨_,.inl h⟩
  · intro y
    obtain ⟨x,h⟩ := m.1.2.1 y
    exact ⟨_,.inl h⟩
  exact fun D d _ _ _ _ _ a b c f => central.2 D d (lift _ _ a) b c (lift _ _ f)

/-- All choices of leg at all four steps, on every point. The same
    motion preserves both forms, the two kernels, quadrance and spread. -/
theorem mf_quarter (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ez : M e z) (zt : M z t) (hit : Links K e t) :
    let Q := Links K
    let A := fun x y => M x y ∨ N x y
    CentralMotion K A ∧
    (∀ s, Transport (Projective.form Q e s) A ∧ Transport (Dual Q e s) A ∧
      Transport (Projective.quadrance Q e s) A ∧ Transport (Projective.spread Q e s) A) ∧
    (∀ x y u, A x y → A y u → IntrinsicSum Q x u o) ∧
    (∀ x y u v w, A x y → A y u → A u v → A v w → SameRow Q x w) ∧
    (∀ x y u v a b, A x u → A y v → Projective.pairing Q e u y a →
       Projective.pairing Q e x v b → Plus Q e f a b o) := by
  intro Q A
  obtain ⟨i,_,ph,lift⟩ := mf_both r m ez zt hit
  have c := mf_action r m ph lift
  obtain ⟨_,_,two,four,skew,_⟩ := ordered_geometry_phase_turn r ph
  refine ⟨c,?_,?_,?_,?_⟩
  · intro s
    exact ⟨ordered_geometry_form r c.1 s,(ordered_geometry_dual r c.1 s).1,
      (ordered_geometry_metrics r c.1 s).2.2⟩
  · exact fun x y u xy yu => (two x u).mp ⟨_,lift _ _ xy,lift _ _ yu⟩
  · exact fun x y u v w xy yu uv vw =>
      (four x w).mp ⟨_,_,_,lift _ _ xy,lift _ _ yu,lift _ _ uv,lift _ _ vw⟩
  exact fun x y u v a b xu yv => skew x y u v a b (lift _ _ xu) (lift _ _ yv)

#print axioms mf_trial
#print axioms mf_both
#print axioms mf_action
#print axioms mf_quarter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
