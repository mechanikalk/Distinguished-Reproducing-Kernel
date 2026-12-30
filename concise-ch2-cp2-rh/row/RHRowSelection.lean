import RHRowSharp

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

/-- Unlabelled partitions of individual rows suffice. The cubic and
    inverse and all their admissible evaluations are read on the
    reconstructed relation, with no externally specified contact. -/
theorem row_selection (h : Concise.ContactInput.datum Q) :
    let accepted (i : X) (U V : X → X → X → Prop) :=
      ContactLevel Q i i ∧ Concise.ContactInput.observe Q i U V
    (∃ e K L, accepted e K L) ∧
    ∀ e K L, accepted e K L → ∀ W : X → X → X → Prop,
      ((∀ x y v, W x y v ↔ ∃ z, K x y z ∧ K x v z) ∨
       (∀ x y v, W x y v ↔ ∃ z, L x y z ∧ L x v z)) →
      let A := PatternContact (RowCompletion W)
      let T := ContactLevel A
      let step (x y p z : X) := ∃ a, ContactProduct T x y p a ∧ IntrinsicSum T p a z
      let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
      let B (x y p z : X) := (T x y ∧ Origin T z) ∨
        (¬ T x y ∧ ∃ b n, Origin T b ∧ IntrinsicSum T x n b ∧ C n y z p)
      hs_member K L (Concise.ContactInput.datum A ∧
        (∀ x y p z, ContactArea T x y p z ↔ C x y p z) ∧
        (∀ i, (∃ U V, accepted i U V) ↔ T i i) ∧
        (∀ i U V, accepted i U V ↔ T i i ∧
          (∀ x y z, U x y z ↔ C x y i z) ∧ (∀ x y z, V x y z ↔ B x y i z)) ∧
        (∀ i U V, accepted i U V ↔
          ContactLevel A i i ∧ Concise.ContactInput.observe A i U V)) := by
  intro accepted
  obtain ⟨start,all⟩ := anchor_selection h
  refine ⟨start,?_⟩
  intro e K L obs W patterns
  obtain ⟨fk,fl⟩ := hs_face_of (((anchor_admit h).2 e K L).mpr obs)
  exact all e K L obs (RowCompletion W) (patterns.imp (row_complete fk) (row_complete fl))

/-- With a single nonzero label, the two original graphs return. -/
theorem row_restore
    (face : hs_face K) (cells : ∀ x y v, U x y v ↔ ∃ z, K x y z ∧ K x v z)
    (out : K x y z) (live : ¬ PatternContact (RowCompletion U) x y) :
    let T := PatternContact (RowCompletion U)
    let C := CellAction T (CalFirst (Contact.Agree T))
    let B := CellAction T (CalSecond (Contact.Agree T))
    let hit := ∃ t, T t t
    let A (u v p a : X) := (¬ hit ∧ C u v p a) ∨ (hit ∧ B u v p a)
    let D (u v p a : X) := (¬ hit ∧ B u v p a) ∨ (hit ∧ C u v p a)
    (∃ p, A x y p z) ∧ (∀ p, A x y p z ↔ hs_unit K p) ∧
    (∀ u v a, K u v a ↔ ∃ p, A x y p z ∧ A u v p a) ∧
    (∀ u v a, hs_mate K u v a ↔ ∃ p, A x y p z ∧ D u v p a) :=
  anchor_restore face (row_complete face cells) out live

/-- One source-level theorem gives the two sharp obstructions
    simultaneously. Even the first direction of the path is free. -/
theorem row_depth (h : Concise.ContactInput.datum Q) :
    ∃ e K L, ContactLevel Q e e ∧ Concise.ContactInput.observe Q e K L ∧
      let A (x y p : X) := ∃ z, K x y z ∧ K x p z
      let B (x y p : X) := ∃ z, L x y z ∧ L x p z
      ∃ n, (RowCompletion A e n n e ∧ ¬ RowThree A e n n e ∧ ¬ RowThree A n e e n) ∧
           (RowCompletion B e e n n ∧ ¬ RowThree B e e n n) := by
  obtain ⟨⟨e,K,L,r,c⟩,admit⟩ := anchor_admit h
  exact ⟨e,K,L,r,c,row_sharp ((admit e K L).mpr ⟨r,c⟩) (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)⟩

#print axioms row_selection
#print axioms row_restore
#print axioms row_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
