import RHCycleLaws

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
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Nonnegativity and the equality case of the compact Gram determinant.
    The pole must be nonzero. The other point may be the zero vector. -/
theorem form_cauchy (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o true a x a x i) (yy : hs_pair Q e o true b y b y j)
    (nj : ¬ SameRow Q j o) (xy : hs_pair Q e o true a x b y m)
    (yx : hs_pair Q e o true b y a x n) (ij : am_mul Q e o i j r) (mn : am_mul Q e o m n s) :
    ∃ g, IntrinsicSum Q s g r ∧ ro_real_square Q e o g ∧
      (SameRow Q g o ↔ ∃ h, hs_smul Q e o h (b,y) (a,x)) := by
  obtain ⟨k,c,u,d,v,drop⟩ := hs_drop_total w (hs_args w xx).1 x yy nj
  obtain ⟨p,l,_,_,_,ll,_,_,pl,jp,_⟩ := hs_decompose w xx yy nj xy yx mn drop
  obtain ⟨g,jl,_⟩ := am_total w (hs_axis w yy) l
  have add := ag_distrib w pl jp jl (aq_comm w ij (hs_axis w yy))
  refine ⟨g,add,ro_product w (compact_square w yy) (compact_square w ll) jl,?_⟩
  have zero : SameRow Q g o ↔ SameRow Q l o :=
    ⟨fun h => ((am_zero w jl).mp h).resolve_left nj,fun h => (am_zero w jl).mpr (.inr h)⟩
  exact zero.trans (((hs_zero w ll).trans (hs_anisotropic w)).trans (drop_zero_iff w yy nj drop))

theorem affine_multiple (w : rw_marked Q e o f M D P) :
    (∃ h, hs_smul Q e o h (e,y) (e,x)) ↔ SameRow Q x y := by
  constructor
  · rintro ⟨h,he,hy⟩
    have eh := am_congr w he (am_one_right w (ad_axis w he)) am_refl am_refl
    exact am_congr w hy am_one_left (am_rev eh) am_refl
  intro eq
  exact ⟨e,am_one_left,am_move w am_one_left am_refl am_refl (am_rev eq)⟩

/-- The unit shell is attained at every scalar in the closed disk.
    Use a real square root of the remaining squared length. -/
theorem compact_disk (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (aa : NormAt Q e o a n) :
    (∃ g, IntrinsicSum Q n g e ∧ ro_real_square Q e o g) ↔
      ∃ x, hs_pair Q e o true a x a x e ∧ hs_pair Q e o true a x e o a := by
  constructor
  · rintro ⟨g,add,u,star,sq⟩
    obtain ⟨v,av,prod⟩ := aa
    have val := norm_pair_axis w (p:=u) (n:=g) ⟨u,star,sq⟩
    exact ⟨u,⟨v,n,g,g,av,prod,val,am_refl,add⟩,
      ⟨e,a,o,o,am_star_one,am_one_right w ra,ap_null w (ra_origin w) u,am_refl,
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) a).2⟩⟩
  rintro ⟨x,⟨v,i,g,h,av,prod,val,gt,add⟩,_⟩
  have eq := norm_unique w aa ⟨v,av,prod⟩
  exact ⟨g,(ag_rows w (am_rev eq) (am_rev gt) am_refl).mp add,ro_diag w val⟩

#print axioms form_cauchy
#print axioms affine_multiple
#print axioms compact_disk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
