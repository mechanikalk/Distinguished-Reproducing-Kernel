import RHMidpoint
import RHCubeDiagonal
import RHLoopRoots
import RHFourCycle
import RHLocalLaws
import RHUnitShift
import RHTraceLimit
import RHJointDefect
import RHContactLaws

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
variable {H : X → X → Prop}

/-- The determinant, interior correction and order comparison of
    the two columns. Order agreement is tested inside the conclusion. -/
def TraceLaws (Q : X → X → Prop) (e o i : X) (S : X → Prop)
    (K L : X → X → X → Prop) : Prop :=
  LocalLaws Q e o i S K L ∧ TwoFiveLaws Q e o i S K L ∧ DeletionLaws Q e o i K L ∧
  ReadLaws Q e o i K L ∧ ContactLaws Q e o i K L ∧
  (∀ p q n m x d t, NormAt Q e o p n → NormAt Q e o q m →
    IntrinsicSum Q q x p → NormAt Q e o x d → (RadialGram Q e o true p q t ↔ t=d)) ∧
  (∀ z b n j a u d, Aligned Q e z → PathTrace Q e o S K L z b o →
    IntrinsicSum Q n z j → IntrinsicSum Q j e a → IntrinsicSum Q n e u → IntrinsicSum Q a d u →
    IntrinsicSum Q z d o ∧ ro_positive Q e o d) ∧
  (∀ s c z b, Casimir Q e o s c → IntrinsicSum Q c e z → PathTrace Q e o S K L z b o →
    TraceApproach Q e o S K L s) ∧
  (∀ s, Aligned Q e s → TraceApproach Q e o S K L s → Critical Q e o s) ∧
  (∃ p q n u v z t, PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
    NormAt Q e o p n ∧ NormAt Q e o q n ∧ SameImage Q e S p q ∧
    am_star Q e o p u ∧ am_star Q e o q v ∧ SplitAt Q e o n z p u ∧
    SplitAt Q e o n t q v ∧ ¬ SameRow Q z t) ∧
  (∀ z b u h v g, Columns Q e o S K L z b u h v g →
    ∃ d, NormAt Q e o b d ∧ QuarterLaw Q e o u h v g d) ∧
  (∀ z b y j, Packet Q e o S K L z e b y j →
    ∃ U H V G, am_mul Q e o b y U ∧ am_mul Q e o b j H ∧ Columns Q e o S K L z b U H V G) ∧
  (∀ z b u h v g, Columns Q e o S K L z b u h v g →
    (∃ d, NormAt Q e o b d ∧ Area Q e o u h v g d) ∧
    (∃ t, Diagonal Q u v g t) ∧
    ((b=e ∧ u=e ∧ h=e ∧ v=o ∧ g=e) ∨ AfterFirst Q e o S K L z b u h v g)) ∧
  (∀ z a u h v g b n x j y k, AfterFirst Q e o S K L z a u h v g →
    ReadingEdge Q e o S K L a b n → NormStep Q e o z n u h x j → NormStep Q e o z n v g y k →
    Columns Q e o S K L z b x j y k ∧
    ∀ t, Diagonal Q x y k t ↔ ∃ d, am_mul Q e o n v d ∧ IntrinsicSum Q t d x) ∧
  (∀ p q r n m l z b t, PrimeEquation Q e o i p → PrimeEquation Q e o i q →
    PrimeEquation Q e o i r → NormAt Q e o p n → NormAt Q e o q m → NormAt Q e o r l →
    CubeReading Q e o S K L z p q r b n m l t → PathTrace Q e o S K L z b t) ∧
  (∀ b t, PathTrace Q e o S K L o b t → ∃ d, NormAt Q e o b d ∧ IntrinsicSum Q d e t) ∧
  (∀ a b t d, SameImage Q e S b a → PathTrace Q e o S K L o a t →
    PathTrace Q e o S K L o b d → t=d) ∧
  (∀ z, Aligned Q e z → (TraceAgreement Q e o S K L z ↔ z=o)) ∧
  (∀ s c z, Aligned Q e s → Casimir Q e o s c → IntrinsicSum Q c e z →
    (TraceAgreement Q e o S K L z ↔ IntrinsicSum Q s s e)) ∧
  (∀ z b, Aligned Q e z → PathTrace Q e o S K L z b o →
    (∃ d r s, NormAt Q e o b d ∧ SameRow Q r o ∧ IntrinsicSum Q d s o ∧ Energy Q e o z r s) ∧
    (∃ a, ro_positive Q e o a ∧ IntrinsicSum Q z a o)) ∧
  (∀ s c z b, Casimir Q e o s c → IntrinsicSum Q c e z → PathTrace Q e o S K L z b o →
    (¬ am_star Q e o s s) ∧ Critical Q e o s) ∧
  (∃ p n s c z d, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
    PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ Casimir Q e o s c ∧
    IntrinsicSum Q c e z ∧ IntrinsicSum Q e z d ∧ IntrinsicSum Q n d o ∧
    PathTrace Q e o S K L z p o) ∧
  ∀ q b s c z, PacketRoot Q e o S K L q b s → Casimir Q e o s c → IntrinsicSum Q c e z →
    ¬ TraceAgreement Q e o S K L z

theorem trace_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (motion : RootMotion Q e H)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    TraceLaws Q e o i (Walk M H o) K L := by
  have eq := (number_layers w pin hi motion).2.2.1
  refine ⟨local_laws w pin hi eq k' l',two_five_laws w pin hi eq k' l',
    deletion_laws w pin k' l' hi,read_laws w pin k' l' hi,contact_laws w pin k' l' hi,
    fun _ _ _ _ _ _ _ => compact_axis w pin,
    fun _ _ _ _ _ _ _ => trace_denominator w pin hi eq k' l',
    fun _ _ _ _ => exact_approach w pin,fun _ => trace_closed w pin hi eq k' l',
    unit_shift w pin hi eq,fun _ _ _ _ _ _ => column_turn w pin hi eq k' l',
    fun _ _ _ _ => packet_columns w pin hi eq k' l',?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => interior_trace w,
    fun _ _ _ _ _ _ _ _ _ => cube_diagonal w pin hi eq k' l',
    fun _ _ p => (trace_zero w pin hi eq k' l' p).2.2,
    fun _ _ _ _ => zero_same_image w pin hi eq k' l',
    fun _ => trace_agreement w pin hi eq k' l',
    fun _ _ _ => midpoint_agreement w pin hi eq k' l',
    fun _ _ rz path => ⟨trace_balance w pin hi eq k' l' rz path,
      trace_negative w pin hi eq k' l' rz path⟩,
    fun _ _ _ _ => trace_line w pin hi eq k' l',first_trace w pin hi eq k' l',
    fun _ _ _ _ _ => packet_disagrees w pin hi eq k' l'⟩
  intro z b u h v g path
  obtain ⟨_,_,_,_,_,_,det⟩ := columns_area w pin hi eq k' l' path
  exact ⟨det,diagonal_total w u v g,strip_first w pin path⟩

#print axioms trace_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
