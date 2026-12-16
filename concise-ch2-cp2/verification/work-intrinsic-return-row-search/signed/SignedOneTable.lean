import SignedSingleOpposite
import SignedPlane

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- A shared direct output at opposite rows is equivalent to a
    shared inverse output at the original rows, even at a pole. -/
theorem hs_shared_inverse (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xn : IntrinsicSum Q x n o) (up : IntrinsicSum Q u p o) :
    (∃ t, K n y t ∧ K p v t) ↔ ∃ z, L x y z ∧ L u v z := by
  constructor
  · rintro ⟨t,h,g⟩
    have k := (first n y t).mp h
    have axis : Aligned Q e t := by
      obtain ⟨a,ny,s⟩ := k
      obtain ⟨_,r,ar⟩ := ac_shift_total w ny.1
      exact am_along ar (ac_shift_unique w r s am_refl)
    obtain ⟨z,tz⟩ := ac_recip_total w axis
    exact ⟨z,(second x y z).mpr ((hs_opposite_cells w xn).mpr ⟨t,k,tz⟩),
      (second u v z).mpr ((hs_opposite_cells w up).mpr ⟨t,(first p v t).mp g,tz⟩)⟩
  rintro ⟨z,h,g⟩
  obtain ⟨t,k,tz⟩ := (hs_opposite_cells w xn).mp ((second x y z).mp h)
  obtain ⟨_,l,sz⟩ := (hs_opposite_cells w up).mp ((second u v z).mp g)
  have st := ac_recip_unique w (hs_inverse_flip w sz) (hs_inverse_flip w tz) am_refl
  exact ⟨t,(first n y t).mpr k,(first p v t).mpr ((ac_move w am_refl am_refl st).1 l)⟩

/-- A total action with a common output on either one of the two
    tables automatically has common outputs on both. -/
theorem hs_both_from_one (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : (∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z) ∨
      (∀ {x y u v}, R x u → R y v → ∃ z, L x y z ∧ L u v z)) :
    ∀ {x y u v}, R x u → R y v → hs_match K L x y u v := by
  intro x y u v xu yv
  obtain ⟨n,xn,_⟩ := (an_group w).inverse x
  obtain ⟨p,np⟩ := all n
  rcases hits with k|l
  · have up := hs_single_opposite w (.inl first) all k xn xu np
    exact ⟨k xu yv,(hs_shared_inverse w first second xn up).mp (k np yv)⟩
  have up := hs_single_opposite w (.inr second) all l xn xu np
  exact ⟨(hs_shared_inverse w first second (an_swap w xn) (an_swap w up)).mpr (l np yv),l xu yv⟩

/-- The corresponding result when a total action exchanges the two
    arguments of one table. Compose with the recovered mirror. -/
theorem hs_reverse_from_one (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : (∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K v u z) ∨
      (∀ {x y u v}, R x u → R y v → ∃ z, L x y z ∧ L v u z)) :
    ∀ {x y u v}, R x u → R y v → hs_match K L x y v u := by
  let B := fun x a => ∃ u, R x u ∧ hs_mirror Q e o f (e,u) (e,a)
  have total : ∀ x, ∃ a, B x a := by
    intro x
    obtain ⟨u,xu⟩ := all x
    obtain ⟨a,ua⟩ := hs_affine_mirror w u
    exact ⟨a,u,xu,ua⟩
  have both : ∀ {x y a b}, B x a → B y b → hs_match K L x y a b := by
    refine hs_both_from_one w first second total ?_
    rcases hits with k|l
    · left
      rintro x y a b ⟨u,xu,ua⟩ ⟨v,yv,vb⟩
      obtain ⟨z,h,g⟩ := k xu yv
      exact ⟨z,h,((hs_whole_mirror w first second vb ua).2.1 z).mp g⟩
    right
    rintro x y a b ⟨u,xu,ua⟩ ⟨v,yv,vb⟩
    obtain ⟨z,h,g⟩ := l xu yv
    exact ⟨z,h,((hs_whole_mirror w first second vb ua).2.2 z).mp g⟩
  intro x y u v xu yv
  obtain ⟨a,ua⟩ := hs_affine_mirror w u
  obtain ⟨b,vb⟩ := hs_affine_mirror w v
  obtain ⟨⟨r,h,k⟩,s,g,l⟩ := both (x := x) (y := y) (a := a) (b := b) ⟨u,xu,ua⟩ ⟨v,yv,vb⟩
  obtain ⟨_,back,other⟩ := hs_whole_mirror w first second vb ua
  exact ⟨⟨r,h,(back r).mpr k⟩,s,g,(other s).mpr l⟩

#print axioms hs_shared_inverse
#print axioms hs_both_from_one
#print axioms hs_reverse_from_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
