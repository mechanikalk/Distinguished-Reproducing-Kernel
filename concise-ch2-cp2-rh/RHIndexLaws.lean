import RHHermitianAction
import RHIndexNewton
import RHIndexConjugate
import RHIndexRoutes
import RHNormalizedCross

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Finite packets use their own label set and any enumeration of it.
    All powers are positive. Existence of eigenvectors is not used. -/
def IndexLaws (Q : X → X → Prop) (e o : X) :=
  ∀ (ι : Type) (I : ι → Prop) H, IndexSum Q o I H →
  (∀ N : ι → ι → X, (∀ i j, I i → I j → Aligned Q e (N i j)) →
    ∃ t z s b d, H (fun i x => x = N i i) t ∧ am_mul Q e o t t d ∧
      H (fun i => IndexProduct Q e o H (fun i j x => x = N i j) (fun i j x => x = N i j) i i) z ∧
      PairFold Q o I H (TwoMinor Q e o N) s ∧ IntrinsicSum Q s s b ∧ IntrinsicSum Q z b d) ∧
  (∀ N, HermitianEntries Q e o I N → ∀ u, (∀ i, I i → Aligned Q e (u i)) →
    (∀ i, I i → ∃ x, H (fun j => am_mul Q e o (u j) (N i j)) x ∧ Aligned Q e x ∧
      ∀ y, H (fun j => am_mul Q e o (u j) (N i j)) y → y = x) ∧
    ∀ U, IndexAction Q e o I H N u U →
      (∀ a, (∃ i, I i ∧ ¬ SameRow Q (u i) o) → (∀ i, I i → am_mul Q e o a (u i) (U i)) →
        am_star Q e o a a) ∧
      ∀ v V, (∀ i, I i → Aligned Q e (v i)) → IndexAction Q e o I H N v V →
        (∀ t, IndexPair Q e o H U v t ↔ IndexPair Q e o H u V t) ∧
        ∀ a b, (∀ i, I i → am_mul Q e o a (u i) (U i)) → (∀ i, I i → am_mul Q e o b (v i) (V i)) →
          (∃ i, I i ∧ ¬ SameRow Q (v i) o) → ¬ SameRow Q a b → IndexPair Q e o H u v o) ∧
  (∀ U F G, IndexPower Q e o H U F G →
    ((∀ i j a, I i → I j → U i j a → Aligned Q e a) →
      ∀ t, H (fun i => F i i) t ↔ H (fun i => G i i e) t) ∧
    ((∀ i j, I i → I j → ∃ x, U i j x) →
      (∀ i j x y, I i → I j → U i j x → U j i y → am_star Q e o x y) →
      (∀ i j x y, I i → I j → F i j x → F j i y → am_star Q e o x y) ∧
      ∃ t, H (fun i => F i i) t ∧ H (fun i => G i i e) t ∧ am_star Q e o t t)) ∧
  (∀ U : ι → ι → X → Prop, (∀ i j a, U i j a → Aligned Q e a) →
    (∀ i j a b, U i j a → U i j b → SameRow Q a b) → (∀ i, ∃ d, U i i d ∧ ro_positive Q e o d) →
    (∀ i j k l x,
      (∃ a b c d, U i k a ∧ U j l b ∧ U i l c ∧ U j k d ∧ CrossFraction Q e o a b c d x) ↔
      (∃ a b c d, Amplitude Q e o U i k a ∧ Amplitude Q e o U j l b ∧
        Amplitude Q e o U i l c ∧ Amplitude Q e o U j k d ∧ CrossFraction Q e o a b c d x)) ∧
    (∀ i W n, EdgeWord Q e o i i W → W U n →
      ∃ d x, W (fun i _ => U i i) d ∧ ro_positive Q e o d ∧ W (Amplitude Q e o U) x ∧
        am_mul Q e o x d n ∧ ∀ p, EndpointPhase Q e o x p ↔ EndpointPhase Q e o n p) ∧
    ∀ F G, IndexPower Q e o H (Amplitude Q e o U) F G →
      ∃ R, WalkRoutes Q e o H (Amplitude Q e o U) G R ∧
        ∀ t, H (fun i => F i i) t ↔ H (fun i => R i i (fun j V => V i j)
          (fun W z => ∃ n d, W U n ∧ W (fun i _ => U i i) d ∧ ro_positive Q e o d ∧
            am_mul Q e o z d n)) t)

theorem index_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    IndexLaws Q e o := by
  intro ι I H sum
  refine ⟨fun _ axis => index_newton_total w pin sum axis,?_,?_,?_⟩
  · intro N entry u ru
    refine ⟨index_row w pin sum entry ru,?_⟩
    intro U au
    refine ⟨fun _ nz => hermitian_eigen w pin sum entry ru nz au,?_⟩
    intro v V rv av
    exact ⟨fun _ => hermitian_action w pin sum entry ru rv au av,
      fun _ _ => hermitian_orthogonal w pin sum entry ru rv au av⟩
  · intro U F G power
    refine ⟨fun axis _ => index_walk_trace w pin sum axis power,?_⟩
    intro all herm
    have axis := index_hermitian_axis w all herm
    obtain ⟨t,tr⟩ := index_total (u':=fun i => F i i) w sum
      (fun i hi => index_power_total w sum axis all power hi hi)
    exact ⟨index_power_hermitian w pin sum all herm power,t,tr,
      (index_walk_trace w pin sum axis power).mp tr,index_power_real w pin sum all herm power tr⟩
  intro U axis single pos
  refine ⟨fun _ _ _ _ _ => normalized_cross w pin axis single pos,
    fun _ _ _ path raw => normalized_phase w pin path axis single pos raw,?_⟩
  intro F G power
  obtain ⟨R,routes⟩ := index_routes power
  exact ⟨R,routes,fun _ => index_normalized_trace w pin sum axis single pos power routes⟩

#print axioms IndexLaws
#print axioms index_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
