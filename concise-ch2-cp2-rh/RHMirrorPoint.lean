import RHGramReverse
import RHTranspose
import RHCompactColumn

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
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- Passing between the three scalar coordinates and the signed plane
    preserves and reflects multiplication by the same scalar. -/
theorem coordinate_scalar (w : rw_marked Q e o f M D P)
    (ax : hp_coords Q e o f (a,b,c) x) (ay : hp_coords Q e o f (a',b',c') y) :
    hs_smul Q e o l (a,x) (a',y) ↔ hp_smul Q e o l (a,b,c) (a',b',c') := by
  constructor
  · rintro ⟨la,lx⟩
    obtain ⟨_,xb,xc⟩ := hs_basis_read w true ax (j:=b) (k:=c) am_refl am_refl
    obtain ⟨_,yb,yc⟩ := hs_basis_read w true ay (j:=b') (k:=c') am_refl am_refl
    obtain ⟨_,lb,_⟩ := am_total w (ad_axis w lx) b
    obtain ⟨_,lc,_⟩ := am_total w (ad_axis w lx) c
    exact ⟨la,am_move w lb am_refl am_refl (hs_unique w (hs_first w xb la lx lb) yb),
      am_move w lc am_refl am_refl (hs_unique w (hs_first w xc la lx lc) yc)⟩
  intro mul
  obtain ⟨u,lx,_⟩ := am_total w (ad_axis w mul.1) x
  obtain ⟨_,_,cf,sum⟩ := hp_coords_scale w ax mul lx
  obtain ⟨_,_,df,add⟩ := ay
  have eq := (an_group w).single ((ag_rows w am_refl (am_congr w cf df am_refl am_refl) am_refl).mp sum) add
  exact ⟨mul.1,am_move w lx am_refl am_refl eq⟩

theorem mirror_point (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o) (rb : Aligned Q e b) (rc : Aligned Q e c) :
    ∃ i j k x y q t, hp_conjugate Q e o (a,b,c) (i,j,k) ∧
      hp_coords Q e o f (a,b,c) x ∧ hp_coords Q e o f (i,j,k) y ∧
      hs_mirror Q e o f (a,x) (i,y) ∧ hs_read Q e o true a x i y q t := by
  obtain ⟨i,ri,ai,_⟩ := am_star_total w ra
  obtain ⟨j,rj,bj,_⟩ := am_star_total w rb
  obtain ⟨k,rk,ck,_⟩ := am_star_total w rc
  obtain ⟨x,ax⟩ := hp_coords_total w (A:=(a,b,c)) ⟨ra,rb,rc⟩
  obtain ⟨y,iy⟩ := hp_coords_total w (A:=(i,j,k)) ⟨ri,rj,rk⟩
  have ni : ¬ SameRow Q i o := fun z => na ((aq_star_zero w ai).mp z)
  obtain ⟨q,t,read⟩ := (hs_domain w (sign:=true) (x:=x) (y:=y) ra ri).mpr
    ⟨fun h => na ((hs_anisotropic w).mp h).1,fun h => ni ((hs_anisotropic w).mp h).1⟩
  exact ⟨i,j,k,x,y,q,t,⟨ai,bj,ck⟩,ax,iy,⟨b,c,j,k,ax,iy,ai,bj,ck⟩,read⟩

/-- The first coordinate fixes the multiplier l once. The same l
    must carry each remaining coordinate to its adjoint. -/
theorem mirror_factor (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (na : ¬ SameRow Q a o) (aa : am_star Q e o a a') (bb : am_star Q e o b b')
    (la : am_mul Q e o l a a') :
    SymmetricRead Q K L b a ↔ am_mul Q e o l b b' := by
  have ra := am_star_axis w aa
  have ni : ¬ SameRow Q a' o := fun h => na ((aq_star_zero w aa).mp h)
  obtain ⟨z,za⟩ := ap_divide w ra (am_star_axis w bb) na
  have rz := ad_axis w za
  have az := aq_comm w za ra
  refine (transpose_ratio w k' l' na rz az).trans ?_
  constructor
  · intro zz
    obtain ⟨u,lb,_⟩ := am_total w (ad_axis w la) b
    have eq := am_star_congr w (ac_star_product w aa zz az (am_compose w la az lb)) bb am_refl
    exact am_move w lb am_refl am_refl eq
  intro lb
  obtain ⟨u,_,zu,_⟩ := am_star_total w rz
  obtain ⟨_,au,_⟩ := am_total w (am_star_axis w (am_star_rev w aa)) u
  have eq := am_star_congr w (ac_star_product w aa zu az au) bb am_refl
  exact am_star_move w zu am_refl ((am_cancel w ni au (am_compose w la az lb)).mpr eq)

#print axioms coordinate_scalar
#print axioms mirror_point
#print axioms mirror_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
