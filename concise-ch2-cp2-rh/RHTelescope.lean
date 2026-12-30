import RHWord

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
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

/-- If p a = q b and q c = r d then p (a c) = r (b d).
    The internal weight q is never divided out. -/
theorem telescope_step (w : rw_marked Q e o f M D P)
    (pa : am_mul Q e o p a s) (qb : am_mul Q e o q b s)
    (qc : am_mul Q e o q c t) (rd : am_mul Q e o r d t)
    (ac : am_mul Q e o a c u) (bd : am_mul Q e o b d v) :
    ∃ z, am_mul Q e o p u z ∧ am_mul Q e o r v z := by
  obtain ⟨z,pu,_⟩ := am_total w (ad_axis w pa) u
  obtain ⟨_,bt,_⟩ := am_total w (ad_axis w bd) t
  obtain ⟨_,rv,_⟩ := am_total w (ad_axis w rd) v
  have sc := am_compose w pa ac pu
  have eq := am_assoc w (aq_comm w qb (ad_axis w bd)) qc sc bt
  have eq' := az_actions w (ap_star_add w) rd bt bd rv
  exact ⟨z,pu,am_move w rv am_refl am_refl (am_rev (am_trans eq eq'))⟩

variable {W : ι → X → Prop}

/-- Edge weights need only be available pointwise. At a shared vertex
    the same witness can be used for the two adjacent edges. -/
theorem word_telescope (w : rw_marked Q e o f M D P) (path : EdgeWord Q e o α β F)
    (weights : ∀ i, ∃ p, W i p)
    (one : ∀ i j a b, U i j a → V i j b →
      ∀ p q, W i p → W j q → ∃ s, am_mul Q e o p a s ∧ am_mul Q e o q b s)
    (h : F U x) (g : F V y)
    (hp : W α p) (hr : W β r) : ∃ z, am_mul Q e o p x z ∧ am_mul Q e o r y z := by
  refine word_compare path (fun i j a b => ∀ p q, W i p → W j q →
    ∃ s, am_mul Q e o p a s ∧ am_mul Q e o q b s) one ?_ h g p r hp hr
  intro i j k a b c d u v first next ac bd l m li mk
  obtain ⟨n,nj⟩ := weights j
  obtain ⟨_,la,nb⟩ := first l n li nj
  obtain ⟨_,nc,md⟩ := next n m nj mk
  exact telescope_step w la nb nc md ac bd

theorem closed_telescope (w : rw_marked Q e o f M D P) (path : EdgeWord Q e o α α F)
    (weights : ∀ i, ∃ p, W i p ∧ ¬ SameRow Q p o)
    (one : ∀ i j a b, U i j a → V i j b →
      ∀ p q, W i p → W j q → ∃ s, am_mul Q e o p a s ∧ am_mul Q e o q b s)
    (h : F U x) (g : F V y) : SameRow Q x y := by
  obtain ⟨p,hp,np⟩ := weights α
  have total : ∀ i, ∃ p, W i p := by
    intro i
    obtain ⟨t,ht,_⟩ := weights i
    exact ⟨t,ht⟩
  obtain ⟨_,px,py⟩ := word_telescope w path total one h g hp hp
  exact (am_cancel w np px py).mpr am_refl

theorem word_adjoint (w : rw_marked Q e o f M D P)
    (path : EdgeWord Q e o α β F)
    (one : ∀ i j a, U i j a → ∃ b, V i j b ∧ am_star Q e o a b)
    (h : F U x) : ∃ y, F V y ∧ am_star Q e o x y := by
  refine word_map path (fun _ _ => am_star Q e o) one ?_ h
  intro _ _ _ _ _ _ d _ ab cd ac
  obtain ⟨v,bd,_⟩ := am_total w (am_star_axis w (am_star_rev w ab)) d
  exact ⟨v,bd,ac_star_product w ab cd ac bd⟩

theorem word_single (w : rw_marked Q e o f M D P) (path : EdgeWord Q e o α β F)
    (one : ∀ i j a b, U i j a → U i j b → SameRow Q a b)
    (h : F U x) (g : F U y) : SameRow Q x y :=
  word_compare path (fun _ _ => SameRow Q) one
    (fun _ _ _ _ _ _ _ _ _ ab cd ac bd => am_congr w ac bd ab cd) h g

#print axioms telescope_step
#print axioms word_telescope
#print axioms closed_telescope
#print axioms word_adjoint
#print axioms word_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
