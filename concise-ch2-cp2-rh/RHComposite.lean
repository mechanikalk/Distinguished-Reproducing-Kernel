import RHTripleReading
import RHDiamond
import RHEuler
import RHChain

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

variable {K L : X → X → X → Prop} {H : X → X → Prop}

/-- Endpoints, path readings and recovery on the same arithmetic walk.
    Norms, intermediate marks and orders are quantified inside the result. -/
def CompositeLaws (Q : X → X → Prop) (e o i : X) (S : X → Prop)
    (K L : X → X → X → Prop) : Prop :=
  EulerLaws Q e o i S ∧
  (∀ n m z, Aligned Q e n → Aligned Q e m → Aligned Q e z →
    ∃ t, Aligned Q e t ∧ ∀ a, PairTrace Q e o n m z a ↔ a=t) ∧
  (∀ n m a b z u v, Aligned Q e n → Aligned Q e m → Aligned Q e a → Aligned Q e b →
    Aligned Q e z → (¬ SameRow Q z o) → PairTrace Q e o n m o u → PairTrace Q e o a b o u →
    PairTrace Q e o n m z v → PairTrace Q e o a b z v → (n=a ∧ m=b) ∨ (n=b ∧ m=a)) ∧
  (∀ n m a b z c v, Aligned Q e n → Aligned Q e m → Aligned Q e a → Aligned Q e b →
    Aligned Q e z → (¬ SameRow Q z o) → am_mul Q e o n m c → am_mul Q e o a b c →
    PairTrace Q e o n m z v → PairTrace Q e o a b z v → (n=a ∧ m=b) ∨ (n=b ∧ m=a)) ∧
  (∀ z b y j, Packet Q e o S K L z e b y j →
    ∃ Y J D, am_mul Q e o b y Y ∧ am_mul Q e o b j J ∧
      IntrinsicSum Q D J Y ∧ ContinuantPath Q e o S K L z b Y D) ∧
  (∀ z p b y k, Via Q e o S K L z p b y k →
    PrimeEquation Q e o i p ∧ ∃ q, PrimeEquation Q e o i q ∧ am_mul Q e o q p b) ∧
  (∀ p q n m b, PrimeEquation Q e o i p → PrimeEquation Q e o i q →
    NormAt Q e o p n → NormAt Q e o q m → am_mul Q e o q p b →
    (∀ c t, NormAt Q e o b c → PairTrace Q e o n m o t → IntrinsicSum Q c e t) ∧
    (∀ z y k, IntrinsicSum Q e z o → Via Q e o S K L z p b y k →
      ∃ Y a, am_mul Q e o b y Y ∧ IntrinsicSum Q a e m ∧ am_mul Q e o n a Y) ∧
    ∀ z, Aligned Q e z →
      (∃ x h y k, Via Q e o S K L z p b x h ∧ Via Q e o S K L z q b y k ∧
        (SameRow Q x y ↔ n=m)) ∧
      (∀ x h y k, Via Q e o S K L z p b x h → Via Q e o S K L z q b y k →
        (SameRow Q x y ↔ n=m)) ∧
      ∀ t y k, PairTrace Q e o n m z t → Via Q e o S K L z p b y k →
        ∃ Y, am_mul Q e o b y Y ∧ ContinuantTwo Q e o n m z Y ∧ IntrinsicSum Q t m Y) ∧
  ∀ z p q r n m l, Aligned Q e z →
    PrimeEquation Q e o i p → PrimeEquation Q e o i q → PrimeEquation Q e o i r →
    NormAt Q e o p n → NormAt Q e o q m → NormAt Q e o r l →
    ∃ b t, Aligned Q e t ∧
      CubeReading Q e o S K L z p q r b n m l t ∧ CubeReading Q e o S K L z p r q b n l m t ∧
      CubeReading Q e o S K L z q p r b m n l t ∧ CubeReading Q e o S K L z q r p b m l n t ∧
      CubeReading Q e o S K L z r p q b l n m t ∧ CubeReading Q e o S K L z r q p b l m n t

theorem composite_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (motion : RootMotion Q e H)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    CompositeLaws Q e o i (Walk M H o) K L := by
  have eq := (number_layers w pin hi motion).2.2.1
  refine ⟨euler_laws w pin hi motion,fun _ _ _ => trace_total w pin,
    fun _ _ _ _ _ _ _ => trace_recover w pin,fun _ _ _ _ _ _ _ => trace_recover_product w pin,
    fun _ _ _ _ => packet_continuant w pin hi eq k' l',
    fun _ _ _ _ _ => via_factors w pin hi eq k' l',?_,
    fun _ _ _ _ _ _ _ => cube_readings w pin hi eq k' l'⟩
  intro p q n m b hp hq pn qm qp
  refine ⟨fun _ _ => diamond_zero w pn qm (aq_comm w qp (gaussian_axis w hp.1)),
    fun _ _ _ => diamond_gap w pin hi eq k' l' hp hq pn qm qp,?_⟩
  intro z rz
  exact ⟨diamond_orders w pin hi eq k' l' hp hq pn qm qp rz,
    fun _ _ _ _ => diamond_equal w pin hi eq k' l' hp hq pn qm qp rz,
    fun _ _ _ => diamond_value w pin hi eq k' l' hp hq pn qm qp rz⟩

#print axioms composite_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
