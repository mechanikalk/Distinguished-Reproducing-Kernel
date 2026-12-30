import RHRivalInterpret

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F] {W : X → X → F} {ρ : F}

/-- At the unit input alone an answer shared by all tests
    selects the dimension. An interpretation vanishing on the unit
    vanishes on the whole table. -/
theorem rival_dimension (unit : ∀ p, ContactProduct Q e e p p)
    (basis : ∀ p, ContactMinor Q e f e f p p)
    (columns : ∀ x y u, ∃ i, ContactColumn Q x y u i)
    (answer : ∃ z, ∀ u v k l i j, ContactColumn Q e e u i → ContactColumn Q e e v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t)
    (prod : ∀ x y p z, ContactProduct Q x y p z → ∀ k, W z k = W x y * W p k)
    (sum : ∀ x y z, IntrinsicSum Q x y z → ∀ k, W z k = W x k + W y k) :
    (∀ x y, W x y = 𝟘) ∨
    (W e e = 𝟙 ∧ testMinor W e f e f = 𝟙 ∧ (∃ A B C D : X → F, ∀ u k, W u k = A u * B k + C u * D k)) := by
  rcases Fld.dec (W e e) 𝟙 with hit|off
  · have live := rival_cross prod sum (basis e) e
    rw [hit,mul1] at live
    have n : testMinor W e f e f ≠ 𝟘 := fun h => Fld.one_ne_zero (live.trans h)
    obtain ⟨z,t⟩ := answer
    apply Or.inr
    refine ⟨hit,live.symm,(rival_selection hit n).1.mp ⟨W z e,?_⟩⟩
    intro u v k l
    have obs := rival_observe prod sum (columns e e) t e u v k l
    rw [hit,mul1,mulC _ (W z e)] at obs
    exact obs.symm
  left
  intro x y
  rcases Fld.dec (W x y) 𝟘 with z|n
  · exact z
  apply False.elim
  apply off
  apply ClaudeModel.mul_cancel n
  rw [mulC _ (W e e),← prod _ _ _ _ (unit x) y,mul1]

theorem rival_uniform (unit : ∀ p, ContactProduct Q e e p p)
    (basis : ∀ p, ContactMinor Q e f e f p p)
    (columns : ∀ x y u, ∃ i, ContactColumn Q x y u i)
    (answer : ∃ z, ∀ u v k l i j, ContactColumn Q e e u i → ContactColumn Q e e v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t)
    (all : ∀ x y p z, ContactArea Q x y p z → ∀ u v k l i j, ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t)
    (prod : ∀ x y p z, ContactProduct Q x y p z → ∀ k, W z k = W x y * W p k)
    (sum : ∀ x y z, IntrinsicSum Q x y z → ∀ k, W z k = W x k + W y k) :
    ((∃ A B C D : X → F, ∀ u k, W u k = A u * B k + C u * D k) ∧
    (∀ x y u v k l, testMinor (testColumn W x y) u v k l =
      (((𝟙 + W x y) * (𝟙 + W x y)) * (𝟙 + W x y)) * testMinor W u v k l)) ∧
    (∀ x y p z, ContactArea Q x y p z → ∀ k, W z k = (((𝟙 + W x y) * (𝟙 + W x y)) * (𝟙 + W x y)) * W p k) := by
  rcases rival_dimension unit basis columns answer prod sum with zero|⟨_,live,pair⟩
  · have pair : ∃ A B C D : X → F, ∀ u k, W u k = A u * B k + C u * D k :=
      ⟨fun _ => 𝟘,fun _ => 𝟘,fun _ => 𝟘,fun _ => 𝟘,fun u k => (zero u k).trans (by dsimp only; fring)⟩
    refine ⟨⟨pair,rival_cubic pair⟩,?_⟩
    intro x y p z _ k
    rw [zero z k,zero p k,Fld.mul_zero]
  have cube := rival_cubic pair
  refine ⟨⟨pair,cube⟩,?_⟩
  intro x y p z hit k
  have h := rival_observe prod sum (columns x y) (all x y p z hit) k e f e f
  rw [cube,live,mul1,one_mul] at h
  exact h

/-- Only the formal datum is supplied. The scalar statement is
    uniform over interpretations of the two operations. It neither
    chooses a field nor requires such an interpretation to exist. -/
theorem rival_datum (h : Concise.ContactInput.datum Q) :
    let R := ContactLevel Q
    ∃ e f, R e e ∧ (∀ p, ContactProduct R e e p p) ∧
    (∀ p, ContactMinor R e f e f p p) ∧ (∀ x y u, ∃ i, ContactColumn R x y u i) ∧
    (∃ z, ∀ u v k l i j, ContactColumn R e e u i → ContactColumn R e e v j →
      ∃ t, ContactMinor R u v k l z t ∧ ContactMinor R i j k l e t) ∧
    ∀ {F : Type} [Fld F] (W : X → X → F),
    (∀ x y p z, ContactProduct R x y p z → ∀ k, W z k = W x y * W p k) →
    (∀ x y z, IntrinsicSum R x y z → ∀ k, W z k = W x k + W y k) →
    ((∃ A B C D : X → F, ∀ u k, W u k = A u * B k + C u * D k) ∧
    (∀ x y u v k l, testMinor (testColumn W x y) u v k l =
      (((𝟙 + W x y) * (𝟙 + W x y)) * (𝟙 + W x y)) * testMinor W u v k l)) ∧
    (∀ x y p z, ContactArea R x y p z → ∀ k, W z k = (((𝟙 + W x y) * (𝟙 + W x y)) * (𝟙 + W x y)) * W p k) := by
  intro R
  obtain ⟨e,⟨o,f,M,D,P,w⟩,_⟩ := rw_comparison.mp (op_prior.mpr h)
  obtain ⟨loop,side⟩ := bare_level w
  obtain ⟨⟨_,v⟩,_⟩ := bare_transfer w side
  obtain ⟨unit,basis,columns⟩ := rival_marks v loop
  obtain ⟨total,all,_⟩ := bare_formula w
  obtain ⟨z,out⟩ := total e e e
  have test := (all e e e z).mp ((out z).mpr am_refl)
  refine ⟨e,f,loop,unit,basis,columns,⟨z,test⟩,?_⟩
  intro L inst W prod sum
  exact rival_uniform unit basis columns ⟨z,test⟩
    (fun x y p a => (all x y p a).mp) prod sum

#print axioms rival_dimension
#print axioms rival_uniform
#print axioms rival_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
