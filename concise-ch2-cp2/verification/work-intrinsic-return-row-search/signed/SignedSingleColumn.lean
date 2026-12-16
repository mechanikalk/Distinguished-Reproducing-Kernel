import SignedUnitSaturation
import SignedOpposites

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

/-- Every diagonal comparison under either readout fixes its squared
    norm. A pole is included by the uniqueness of extended reciprocal. -/
theorem hs_single_diagonal (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (hit : ∃ z, K x x z ∧ K u u z) (xx : ap_value Q e o x x a) :
    ap_value Q e o u u a := by
  obtain ⟨z,h,g⟩ := hit
  rcases face with k|l
  · obtain ⟨b,v,s⟩ := (k x x z).mp h
    obtain ⟨c,t,q⟩ := (k u u z).mp g
    have cb := hs_fixed_shift w (aq_star w t t) (aq_star w v v) q s
    exact ap_compat w t am_refl am_refl (am_trans cb (ap_unique w v xx))
  obtain ⟨b,i,r,v,bi,s,rz⟩ := (l x x z).mp h
  obtain ⟨c,j,_,t,cj,q,pz⟩ := (l u u z).mp g
  have pr := ac_recip_unique w (hs_inverse_flip w pz) (hs_inverse_flip w rz) am_refl
  have si := ro_difference w (aq_star w v v) am_star_zero bi
  have sj := ro_difference w (aq_star w t t) am_star_zero cj
  have ji := hs_fixed_shift w sj si (hs_shift_move w q am_refl pr) s
  have cb := an_unique w (an_swap w ((ag_rows w am_refl ji am_refl).mp cj)) (an_swap w bi)
  exact ap_compat w t am_refl am_refl (am_trans cb (ap_unique w v xx))

theorem hs_column_reciprocal (w : rw_marked Q e o f M D P)
    (yv : IntrinsicSum Q y v o) (g : ac_partner Q e o x v z) :
    ∃ t, ac_compact Q e o x y t ∧ ac_recip Q e o t z := by
  obtain ⟨u,xu,_⟩ := (an_group w).inverse x
  obtain ⟨t,⟨a,h,s⟩,r⟩ := (hs_opposite_cells w xu).mp g
  exact ⟨t,⟨a,hs_two_negatives w (an_swap w xu) (an_swap w yv) h,s⟩,r⟩

/-- At each column y there is a common target column p for all
    direct comparisons. With the inverse readout we use an image of
    the opposite column, then negate it. No linearity is assumed. -/
theorem hs_single_column (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (all : ∀ x, ∃ u, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z)
    (yy : ap_value Q e o y y b) :
    ∃ p, ap_value Q e o p p b ∧
      ∀ {x u}, R x u → ∃ z, ac_compact Q e o x y z ∧ ac_compact Q e o u p z := by
  have diag {i j : X} (ij : R i j) (v : ap_value Q e o i i b) :=
    hs_single_diagonal w face (hits ij ij) v
  rcases face with k|l
  · obtain ⟨p,yp⟩ := all y
    refine ⟨p,diag yp yy,?_⟩
    intro x u xu
    obtain ⟨z,h,g⟩ := hits xu yp
    exact ⟨z,(k x y z).mp h,(k u p z).mp g⟩
  obtain ⟨v,yv,_⟩ := (an_group w).inverse y
  obtain ⟨i,vi⟩ := all v
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  refine ⟨p,hs_two_negatives w ip ip (diag vi (hs_two_negatives w yv yv yy)),?_⟩
  intro x u xu
  obtain ⟨z,h,g⟩ := hits xu vi
  obtain ⟨t,xy,tz⟩ := hs_column_reciprocal w yv ((l x v z).mp h)
  obtain ⟨_,up,sz⟩ := hs_column_reciprocal w (an_swap w ip) ((l u i z).mp g)
  have st := ac_recip_unique w (hs_inverse_flip w sz) (hs_inverse_flip w tz) am_refl
  exact ⟨t,xy,(ac_move w am_refl am_refl st).1 up⟩

#print axioms hs_single_diagonal
#print axioms hs_column_reciprocal
#print axioms hs_single_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
