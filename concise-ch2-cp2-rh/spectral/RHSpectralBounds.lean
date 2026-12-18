import RHSpectralCoordinates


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
variable {A B C U V W : X × X} {R S T Z : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ u₃ u₄ : ι → X}

/-- The finite spectral assertions recorded in the solution. This
    abbreviation is only used as an output of the point equation. -/
def GramBounds (Q : X → X → Prop) (e o f : X) :=
  (∀ sign, ∀ i j k, Aligned Q e i → Aligned Q e j → Aligned Q e k →
    ∃ A : X × X, Aligned Q e A.1 ∧ GramEntry Q e o sign (e,o) A i ∧
      GramEntry Q e o sign (o,e) A j ∧ GramEntry Q e o sign (o,f) A k ∧
      ∀ B, GramEntry Q e o sign (e,o) B i → GramEntry Q e o sign (o,e) B j →
        GramEntry Q e o sign (o,f) B k → SameRow Q A.1 B.1 ∧ SameRow Q A.2 B.2) ∧
  ∀ (ι : Type) (I : ι → Prop) (H : (ι → X → Prop) → X → Prop) (Y : ι → X × X),
  IndexSum Q o I H → (∀ i, I i → Aligned Q e (Y i).1) →
  (∀ sign,
    (∀ u : ι → X, (∀ i, I i → Aligned Q e (u i)) →
    ∃ T, hp_axes Q e T ∧ ∀ i, I i →
      (∃ t, GramRead Q e o sign H Y u (Y i) t) ∧
      (∃ b c, hp_coords Q e o f ((Y i).1,b,c) (Y i).2) ∧
      ∀ b c, hp_coords Q e o f ((Y i).1,b,c) (Y i).2 →
        ∀ t, GramRead Q e o sign H Y u (Y i) t → hp_dot Q e o T ((Y i).1,b,c) t) ∧
    (∀ (N : ι → ι → X), (∀ i j, I i → I j → GramEntry Q e o sign (Y i) (Y j) (N i j)) →
      HermitianEntries Q e o I N ∧ ∀ u v, IndexAction Q e o I H N u v ↔
        ∀ i, I i → GramRead Q e o sign H Y u (Y i) (v i)) ∧
    (∀ c u₁, GramEigen Q e o sign I H Y c u₁ → am_star Q e o c c ∧
      (∀ b u₂, GramEigen Q e o sign I H Y b u₂ → ¬ SameRow Q c b →
        IndexPair Q e o H u₁ u₂ o) ∧
      ∀ u₂, (∀ i, I i → Aligned Q e (u₂ i)) →
        ¬ ∀ i, I i → ∃ b r, am_mul Q e o c (u₂ i) b ∧
      GramRead Q e o sign H Y u₂ (Y i) r ∧ IntrinsicSum Q b (u₁ i) r) ∧
    ∀ (κ : Type) (J : κ → Prop) (G : (κ → X → Prop) → X → Prop)
      (vals : κ → X) (F : κ → ι → X), IndexSum Q o J G →
      (∀ i, J i → GramEigen Q e o sign I H Y (vals i) (F i)) →
      (∀ i j, J i → J j → i ≠ j → IndexPair Q e o H (F i) (F j) o) →
      (∀ i, J i → ¬ (¬ SameRow Q (vals i) o)) ∨
        ∃ a b c, (J a ∧ (¬ SameRow Q (vals a) o)) ∧ (J b ∧ (¬ SameRow Q (vals b) o)) ∧ (J c ∧ (¬ SameRow Q (vals c) o)) ∧
          ∀ i, J i → (¬ SameRow Q (vals i) o) → a = i ∨ b = i ∨ c = i) ∧
  (∀ u t, (∀ i, I i → Aligned Q e (u i)) → GramMixed Q e o true H Y u u t →
    ro_real_square Q e o t) ∧
  (∀ c u, GramEigen Q e o true I H Y c u → ro_real_square Q e o c) ∧
  ∀ (κ : Type) (J : κ → Prop) (G : (κ → X → Prop) → X → Prop)
      (vals : κ → X) (F : κ → ι → X), IndexSum Q o J G →
      (∀ i, J i → GramEigen Q e o false I H Y (vals i) (F i)) →
      (∀ i j, J i → J j → i ≠ j → IndexPair Q e o H (F i) (F j) o) →
      ((∀ i, J i → ¬ (ro_positive Q e o (vals i))) ∨
        ∃ a b, (J a ∧ (ro_positive Q e o (vals a))) ∧ (J b ∧ (ro_positive Q e o (vals b))) ∧
          ∀ i, J i → (ro_positive Q e o (vals i)) → a = i ∨ b = i) ∧
      ((∀ i, J i → ¬ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals i) p o)) ∨
        ∃ a, (J a ∧ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals a) p o)) ∧
          ∀ i, J i → (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals i) p o) → a = i)

theorem spectral_bounds (w : rw_marked Q e o f M D P) : GramBounds Q e o f := by
  refine ⟨spectral_coordinates w,?_⟩
  intro ι I H Y sum ry
  refine ⟨?_,fun _ _ ru mixed => spectral_psd w sum ry ru mixed,
    fun _ _ eig => spectral_nonnegative w sum ry eig,?_⟩
  · intro sign
    refine ⟨spectral_rank w sum ry sign,fun _ entry => spectral_matrix w sum entry,?_,?_⟩
    · intro c u eig
      exact ⟨(spectral_eigen w sum ry eig).1,
        fun _ _ other => spectral_orthogonal w sum ry eig other,
        fun _ rv => spectral_chain w sum ry eig rv⟩
    exact fun _ _ _ _ _ enum family orth => spectral_count_three w sum ry enum family orth
  intro κ J G vals F enum family orth
  exact ⟨spectral_count_two w sum ry enum family orth,spectral_count_one w sum ry enum family orth⟩

#print axioms GramBounds
#print axioms spectral_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
