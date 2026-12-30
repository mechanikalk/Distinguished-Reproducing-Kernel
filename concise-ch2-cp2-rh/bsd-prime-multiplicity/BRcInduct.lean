import BRcProduct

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- Removing an occurrence need not remove the most recently inserted
    factor. Keep the induction hypothesis for every shorter length. -/
theorem brc_induct (w : rw_marked Q e o f M D P) (prod : BRcProduct Q e o t j u)
    (R : X → X → Prop)
    (base : ∀ i, SameRow Q i o → R i e)
    (step : ∀ j k d p v, BRcProduct Q e o t j d → IntrinsicSum Q j e k →
      CountPrime Q e o p → ¬ CountDvd Q e o p t → am_mul Q e o p d v →
      R j d → (∀ l a, BRcProduct Q e o t l a → IntrinsicSum Q l e j → R l a) → R k v) :
    R j u := by
  refine row_count_descent w (fun i => ∀ b, BRcProduct Q e o t i b → R i b) ?_
    (brc_data w prod).1 u prod
  intro k _ ih v path
  refine (path (fun k v => BRcProduct Q e o t k v ∧
    ((∀ y, rc_count Q e o y → Smaller Q e o y k → ∀ b, BRcProduct Q e o t y b → R y b) →
      R k v)) (fun _ jo => ⟨fun _ start _ => start _ jo,fun _ => base _ jo⟩) ?_).2 ih
  rintro j k a p b ⟨old,_⟩ jk hp pt pa
  refine ⟨fun S start more => more j k a p b (old S start more) jk hp pt pa,?_⟩
  intro shorter
  have lt : Smaller Q e o j k := ⟨e,count_one w,am_one_live w,jk⟩
  refine step j k a p b old jk hp pt pa (shorter j (brc_data w old).1 lt a old) ?_
  intro l c sub lj
  exact shorter l (brc_data w sub).1 (bh_then w ⟨e,count_one w,lj⟩ lt) c sub

#print axioms brc_induct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
