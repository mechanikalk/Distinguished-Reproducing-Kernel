import RHPolarize
import RHDualRead
import RHMetricReturn
import Response

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g h : X}

/-- Projective readings on the recovered frame. The second face is used
    precisely where it has a reading. The scalar-axis distance uses only
    the compact face. -/
def MetricLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  (∀ x t, RadialGram Q e o true x o t ↔ ap_value Q e o x x t) ∧
  (∀ p q n m x d t, NormAt Q e o p n → NormAt Q e o q m →
    IntrinsicSum Q q x p → NormAt Q e o x d → (RadialGram Q e o true p q t ↔ t=d)) ∧
  (∀ H, RootMotion Q e H →
    (∀ p q a, MeasuredPair Q e o H p q a ↔ ap_value Q e o p q a) ∧
    (∀ a b, am_star Q e o a b ↔ MeasuredPair Q e o H a e a ∧ MeasuredPair Q e o H e a b) ∧
    ∀ a x y, am_mul Q e o a x y ↔ MeasuredPair Q e o H a e a ∧
      ∀ t, ∃ b d c, MeasuredPair Q e o H x t b ∧ MeasuredPair Q e o H e b d ∧
        MeasuredPair Q e o H a d c ∧ MeasuredPair Q e o H y t c) ∧
  (∀ R i, rax_solution R i K L → i = e ∧ Origin R o ∧
    (∀ sign x y d, RadialGram Q e o sign x y d ↔ RadialGram R i o sign x y d) ∧
    (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
    (∀ x y z, am_mul Q e o x y z ↔ am_mul R i o x y z)) ∧
  ∀ p q, ∃ x d n m a b g h z, IntrinsicSum Q q x p ∧ ap_value Q e o x x d ∧
    (SameRow Q d o ↔ SameRow Q p q) ∧ ap_value Q e o p p n ∧ ap_value Q e o q q m ∧
    ap_value Q e o p q a ∧ ap_value Q e o q p b ∧ am_mul Q e o n m g ∧
    am_mul Q e o a b h ∧ IntrinsicSum Q h z g ∧
    (∀ k l, DualRead Q e o p q k l ↔ (∃ i j, hs_read Q e o false e p e q i j) ∧ k=d ∧ l=z) ∧
    (¬ SameRow Q g o → ∀ r, (∃ t, aq_read Q e o p q r t) ↔ am_mul Q e o r g z)

theorem metric_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : MetricLaws Q e o K L := by
  refine ⟨fun _ _ => compact_diagonal w pin,
    fun _ _ _ _ _ _ _ => compact_axis w pin,
    fun _ h => ⟨fun _ _ _ => measured_pair w pin h,fun _ _ => measured_star w pin h,
      fun _ _ _ => measured_action w pin h⟩,fun _ _ => radial_return w pin k' l',?_⟩
  intro p q
  obtain ⟨x,d,qx,xd,zero⟩ := plane_distance w p q
  obtain ⟨n,pp,_⟩ := ap_total w p p
  obtain ⟨m,qq,_⟩ := ap_total w q q
  obtain ⟨a,pq,_⟩ := ap_total w p q
  obtain ⟨b,qp,_⟩ := ap_total w q p
  obtain ⟨g,nm,_⟩ := am_total w pp.1 m
  obtain ⟨h,ab,_⟩ := am_total w pq.1 b
  obtain ⟨z,area⟩ := (an_group w).reversible.onto h g
  exact ⟨x,d,n,m,a,b,g,h,z,qx,xd,zero,pp,qq,pq,qp,nm,ab,area,
    fun _ _ => dual_read_iff w pin pp qq pq qp nm ab area qx xd,
    fun live _ => dual_spread w pp qq pq qp nm ab area live⟩

/-- Membership uses the very tables recovered from the datum. -/
theorem metric_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, Origin Q o ∧ hs_shared Q e K L ∧ MetricLaws Q e o K L ∧
      hs_member K L (MetricLaws Q e o K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have laws := metric_laws w pin k' l'
  exact ⟨e,o,K,L,ra_origin w,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

#print axioms metric_laws
#print axioms metric_from_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
