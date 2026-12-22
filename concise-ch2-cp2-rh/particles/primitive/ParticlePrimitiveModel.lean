import ParticlePrimitiveReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_primitive_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k H : X) (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      (∃ i, Turn Q e o i) ∧ IntrinsicSum Q H H e ∧
      (∀ a b, ProjectionCensus Q e o e a b ↔ SameRow Q a r ∧ SameRow Q b k) ∧
      (∀ c, ReportRectangle Q e o e e c ↔ SameRow Q c k) ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o ∧
      (∀ x, ∃ n q s z, ap_value Q e o x x n ∧ hs_read Q e o true e x e o q s ∧
        OperatorRead Q e o K 𝓣 x z) ∧
      (VariableAtom Q e o K L (PowerSpace Q e o K e) ∧
        ¬ ProductMember Q e o K L (PowerSpace Q e o K e)) ∧
      (∀ F', (OperatorGain Q e o 𝓣 H F' ↔ PowerSpace Q e o K e F') ∧
        (PowerSpace Q e o K e F' ↔ ∃ u, ∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
        (∀ u v, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
          (∀ x a, F' x a ↔ ap_value Q e o x v a) → SameRow Q u v)) ∧
      (¬ ∃ F', OutputRows Q F' ∧ ∀ x y a b, F' x a → F' y b →
        ∃ c z, am_star Q e o b c ∧ am_mul Q e o a c z ∧ ap_value Q e o x y z) ∧
      (∃ F' G', PairResolution Q e o F' G') ∧
      (∀ F' G', (PairResolution Q e o F' G' ↔
        ∃ u v, PlaneFrame Q e o e u v ∧
        (∀ x a, F' x a ↔ ap_value Q e o x u a) ∧ (∀ x a, G' x a ↔ ap_value Q e o x v a)) ∧
        (∀ i j, PlaneFrame Q e o e i j →
          (PairResolution Q e o F' G' ↔ hs_isometry K (JointReading Q e o i j F' G')) ∧
          (PairResolution Q e o F' G' ↔ hs_isometry L (JointReading Q e o i j F' G'))) ∧
        (PairResolution Q e o F' G' →
          OperatorGain Q e o 𝓣 H F' ∧ OperatorGain Q e o 𝓣 H G' ∧
          ∃ u v, PlaneFrame Q e o e u v ∧
          F' u e ∧ F' v o ∧ G' u o ∧ G' v e ∧
          (∀ x, F' x o ↔ ∃ a, am_mul Q e o a v x) ∧
          (∀ x, G' x o ↔ ∃ a, am_mul Q e o a u x) ∧
          (¬ ∃ a, ∀ x b c, F' x b → G' x c → am_mul Q e o a b c) ∧
          ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' u v ∧ R' v u ∧
            ∀ x y, R' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))) ∧
      (∀ F', (∃ G', PairResolution Q e o F' G') ↔
        ∃ u, ap_value Q e o u u e ∧ ∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
      (∀ F' u n q s z, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ap_value Q e o u u n → hs_read Q e o true e u e o q s → OperatorRead Q e o K 𝓣 u z →
        ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
        (Critical Q e o s ↔ am_mul Q e o H H z) ∧
        (Critical Q e o s ↔ ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' u e)) ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∀ u G', ap_value Q e o u u e →
        (PairResolution Q e o (fun x a => ap_value Q e o x u a) G' ↔
          ∃ v R', ReverseReading K L R' ∧ (∀ x y, R' x y → K x y e ∧ L x y e) ∧ R' u v ∧
          (∀ x a, G' x a ↔ ap_value Q e o x v a))) ∧
      (∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e) ∧
      ∀ R', ReverseReading K L R' →
        ((∀ x y, R' x y → K x y e ∧ L x y e) ↔ ∀ x u v, R' x u → R' u v → IntrinsicSum Q x v o) ∧
        ((∀ {x y z u v p}, R' x u → R' y v → R' z p →
          IntrinsicSum Q x y z → IntrinsicSum Q u v p) ∧
        (∀ {x y u v a b}, R' x u → R' y v → am_star Q e o a b →
          am_mul Q e o a x y → am_mul Q e o b u v)) ∧
        (∀ i x y u v p, Turn Q e o i → R' x u → R' y v →
          am_mul Q e o i x y → am_mul Q e o i u p → IntrinsicSum Q p v o) ∧
        ((∀ x y, R' x y → K x y e ∧ L x y e) →
          (∀ x y u v a b, R' x u → R' y v → ap_value Q e o x v a →
            ap_value Q e o y u b → IntrinsicSum Q a b o) ∧
          (∀ x u v p q, R' x u → R' u v → R' v p → R' p q →
            SameRow Q q x ∧ (SameRow Q v x ↔ SameRow Q x o)) ∧
          (∀ S', ReverseReading K L S' → (∀ x y, S' x y → K x y e ∧ L x y e) →
            ∃ a, NormAt Q e o a e ∧
              (∀ x y z, R' x y → S' x z → am_mul Q e o a y z) ∧
              ∀ b, (∀ x y z, R' x y → S' x z → am_mul Q e o b y z) → SameRow Q b a) ∧
          ∀ a, NormAt Q e o a e →
            ∃ S', ReverseReading K L S' ∧ (∀ x y, S' x y → K x y e ∧ L x y e) ∧
              ∀ x y, S' x y ↔ ∃ z, R' x z ∧ am_mul Q e o a z y) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_primitive_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,H,𝓣,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,k,H,𝓣,ee,origin,solution,found⟩

#print axioms particle_primitive_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
