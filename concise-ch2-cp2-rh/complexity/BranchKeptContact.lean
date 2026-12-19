import BranchRestored

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- One positive entry on each side forces a positive product on
    every replacement with these entries, provided the first table
    retains the supplied alternatives. A blank factor cannot start
    a positive product. -/
theorem branch_product_contact (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    ∀ U V, named U → named V → ∀ i j, ReadThrough Q U V i j →
      ∃ k z, U i k ∧ V z j ∧
        ∀ A (C : X → X → Prop), named A → A i k → C z j → ReadThrough Q A C i j := by
  intro blank named U V u v i j h
  obtain ⟨z,row,p⟩ := h
  have r := v.resolve_right (fun no => no z j p)
  obtain ⟨k,col⟩ := views_row (views_reverse (views_transpose r)) j
  have hit := (row k).mpr ((col z).mp p)
  have t := u.resolve_right (fun no => no i k hit)
  refine ⟨k,z,hit,p,?_⟩
  intro A C a q s
  have x := a.resolve_right (fun no => no i k q)
  have eq := ((branch_identify w ee t).2 i k hit A x).mp q
  exact ⟨z,fun l => (eq i l).symm.trans (row l),s⟩

/-- Trace a positive contact through composition on changing inputs.
    Supports of two incoming contacts suffice jointly. Through a fixed
    probe both occurrences of the varying table need only one of
    its contacts, even to keep the entire response. -/
theorem branch_kept_contact (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let seen := fun d R (H : (X → X → Prop) → Prop) (B C : X → Prop) =>
      ∀ j, level d R (target Q e j) → H (target Q e j) → (B j ↔ C j)
    let single := fun m R (B : X → Prop) =>
      binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
      ∀ U, level m R U → (∃ j, query Q e j U) ∧
        ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
    let keeps := fun d m R B H (W : (X → Prop) → X → X → Prop) i j =>
      ∀ C, single m R C → seen d R H B C → W C i j
    let available := fun m R (W : (X → Prop) → X → X → Prop) =>
      ∀ C, single m R C → named (W C)
    ∀ d m R B, single m R B → ∀ W Z, available m R W → available m R Z →
      (∀ i j, ReadThrough Q (W B) (Z B) i j →
        ∃ k z, W B i k ∧ Z B z j ∧
          ∀ F G, keeps d m R B F W i k → keeps d m R B G Z z j →
            keeps d m R B (fun A => F A ∨ G A) (fun C => ReadThrough Q (W C) (Z C)) i j) ∧
      (∀ S, SameViews Q S → ∀ i j, query S i j (W B) →
        ∃ k, W B e k ∧ ∀ H, keeps d m R B H W e k →
          ∀ C, single m R C → seen d R H B C →
            ∀ T, SameViews Q T → ∀ x y, query T x y (W B) ↔ query T x y (W C)) := by
  intro equal move stage level stable binary blank named query target avoids seen single keeps available
  intro d m R B b W Z left right
  constructor
  · intro i j h
    obtain ⟨k,z,p,q,step⟩ := branch_product_contact w ee _ _ (left B b) (right B b) i j h
    refine ⟨k,z,p,q,?_⟩
    intro F G f g C c same
    exact step _ _ (left C c)
      (f C c (fun l a u => same l a (.inl u))) (g C c (fun l a u => same l a (.inr u)))
  intro S _ i j h
  obtain ⟨_,_,y,_,p⟩ := h
  have u := (left B b).resolve_right (fun no => no y j p)
  obtain ⟨⟨k,hit⟩,pin⟩ := branch_identify w ee u
  refine ⟨k,hit,?_⟩
  intro H keep C c same T _ x z
  have q := keep C c same
  have v := (left C c).resolve_right (fun no => no e k q)
  have eq := (pin e k hit _ v).mp q
  exact branch_product_congr eq
    (branch_product_congr (Q:=Q) (show equal T T from fun _ _ => Iff.rfl) eq) x z

#print axioms branch_product_contact
#print axioms branch_kept_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
