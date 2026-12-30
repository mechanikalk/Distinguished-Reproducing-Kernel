import RHStabilityCycles


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

variable {R S : (X × X) → (X × X) → Prop} {Y₁ Y₂ Z₁ Z₂ : ι → X}

/-- Joint invariance of the geometric tests for the selected pair.
    The two actions can be different. The normalized diagonal is checked
    as an actual finite sum, with every entry retained. -/
theorem locality_transport (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : hs_preserves Q e o true R) (other : hs_preserves Q e o false S)
    (move : ∀ i, ChartPart Q e o R (Y₁ i) (Z₁ i))
    (change : ∀ i, ChartPart Q e o S (Y₂ i) (Z₂ i))
    (ball : ∀ i, rball Q e o (Y₂ i))
    (sum : IndexSum Q o I H) (phase cross : X → X → Prop) :
    (StabilityLocal Q e o K L I Y₁ Y₂ phase cross ↔ StabilityLocal Q e o K L I Z₁ Z₂ phase cross) ∧
    PacketPositive Q e o I H (fun i j => Amplitude Q e o K (Y₁ i) (Y₁ j)) ∧
    PacketPositive Q e o I H (fun i j => Amplitude Q e o K (Z₁ i) (Z₁ j)) ∧
    (∀ i t, StabilityDiagonal Q e o L H Y₂ i t ↔ StabilityDiagonal Q e o L H Z₂ i t) ∧
    ((∃ t, ∀ i, I i → StabilityDiagonal Q e o L H Y₂ i t) ↔
      ∃ t, ∀ i, I i → StabilityDiagonal Q e o L H Z₂ i t) := by
  have diag := locality_diagonal w pin k' l' other change ball sum
  have tri := locality_triple w pin k' l' law other move change ball
  refine ⟨?_,locality_positive w pin k' sum Y₁,locality_positive w pin k' sum Z₁,
    diag,fun ⟨t,h⟩ => ⟨t,fun i hi => (diag i t).mp (h i hi)⟩,
    fun ⟨t,h⟩ => ⟨t,fun i hi => (diag i t).mpr (h i hi)⟩⟩
  constructor
  · intro h
    constructor
    · intro i j k hi hj hk a b u v
      exact h.1 i j k hi hj hk a b ((tri i j k a).1.mpr u) ((tri i j k b).2.mpr v)
    intro i j k l hi hj hk hl a b u v
    exact h.2 i j k l hi hj hk hl a b
      ((chart_cross w law (move i) (move j) (move k) (move l)).mpr u)
      ((chart_cross w other (change i) (change j) (change k) (change l)).mpr v)
  intro h
  constructor
  · intro i j k hi hj hk a b u v
    exact h.1 i j k hi hj hk a b ((tri i j k a).1.mp u) ((tri i j k b).2.mp v)
  intro i j k l hi hj hk hl a b u v
  exact h.2 i j k l hi hj hk hl a b
    ((chart_cross w law (move i) (move j) (move k) (move l)).mp u)
    ((chart_cross w other (change i) (change j) (change k) (change l)).mp v)

/-- Restrictions and the exact boundary for a product of characters. -/
def StabilityRestriction (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  (∀ (ι : Type) (I J : ι → Prop) Y Z phase cross,
    (∀ i, J i → I i) → StabilityLocal Q e o K L I Y Z phase cross →
      StabilityLocal Q e o K L J Y Z phase cross) ∧
  (∀ m n p, IntrinsicSum Q m n p → WeightTrivial Q e o p →
    (WeightTrivial Q e o m ↔ WeightTrivial Q e o n)) ∧
  (∀ (ι : Type) (I : ι → Prop) (χ : ι → X),
    (∀ i, I i → WeightTrivial Q e o (χ i)) ↔
    ∀ J H, IndexSum Q o J H → (∀ i, J i → I i) →
      ∀ t, H (fun i x => x = χ i) t → WeightTrivial Q e o t) ∧
  (∃ n, Whole Q e o e ∧ Whole Q e o n ∧ IntrinsicSum Q e n o ∧
      WeightTrivial Q e o o ∧ ¬ WeightTrivial Q e o e ∧ ¬ WeightTrivial Q e o n ∧
      ∃ z p q, MuSix Q e o z ∧ WeightValue Q e o z e p ∧ WeightValue Q e o z n q ∧
        am_mul Q e o p q e ∧ ¬ SameRow Q p e ∧ ¬ SameRow Q q e) ∧
  (∃ (I J : X → Prop), ∃ H G, IndexSum Q o I H ∧ IndexSum Q o J G ∧
      (∀ i, J i → I i) ∧ (∃ i, I i ∧ ¬ J i) ∧ (∀ i, I i → Whole Q e o i) ∧
      H (fun i x => x = i) o ∧ G (fun i x => x = i) e ∧
      WeightTrivial Q e o o ∧ ¬ WeightTrivial Q e o e)

theorem locality_restriction (w : rw_marked Q e o f M D P) :
    StabilityRestriction Q e o K L :=
  ⟨fun _ _ _ _ _ phase cross sub => locality_restrict sub phase cross,
    fun _ _ _ => locality_complement w,locality_all w,locality_opposite w,locality_union w⟩

def StabilityTransport (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  ∀ (ι : Type) (I : ι → Prop) H (Y₁ Y₂ Z₁ Z₂ : ι → X) R S phase cross,
    hs_preserves Q e o true R → hs_preserves Q e o false S →
    (∀ i, ChartPart Q e o R (Y₁ i) (Z₁ i)) → (∀ i, ChartPart Q e o S (Y₂ i) (Z₂ i)) →
    (∀ i, rball Q e o (Y₂ i)) → IndexSum Q o I H →
    (StabilityLocal Q e o K L I Y₁ Y₂ phase cross ↔ StabilityLocal Q e o K L I Z₁ Z₂ phase cross) ∧
    PacketPositive Q e o I H (fun i j => Amplitude Q e o K (Y₁ i) (Y₁ j)) ∧
    PacketPositive Q e o I H (fun i j => Amplitude Q e o K (Z₁ i) (Z₁ j)) ∧
    (∀ i t, StabilityDiagonal Q e o L H Y₂ i t ↔ StabilityDiagonal Q e o L H Z₂ i t) ∧
    ((∃ t, ∀ i, I i → StabilityDiagonal Q e o L H Y₂ i t) ↔
      ∃ t, ∀ i, I i → StabilityDiagonal Q e o L H Z₂ i t)

#print axioms locality_transport
#print axioms StabilityRestriction
#print axioms locality_restriction
#print axioms StabilityTransport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
