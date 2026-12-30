import BYzTrace
import BYzSquareBase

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Replacing the translation by its residue leaves every ordinate
    test unchanged, hence also the signed reading. -/
theorem byz_trace_residue (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hc : Whole Q e o c)
    (eq : BVAt Q e o p d c) (first : BYzTrace Q e o A p d a)
    (second : BYzTrace Q e o A p c b) : SameRow Q a b := by
  obtain ⟨u,left,ua⟩ := first
  obtain ⟨v,right,vb⟩ := second
  have uv : SameRow Q u v := by
    refine byz_match w (byz_col w hp hA hc) ?_ left right
    rintro x i j _ ⟨r,xr,C,s,row,scan⟩ ⟨t,xt,root⟩
    refine byz_root_same w hp (byz_cubic_same w am_refl xr xt) am_refl
      ⟨C,s,?_,scan⟩ root
    intro l y hy yp yl
    have old := row l y hy yp yl
    constructor
    · intro yes
      obtain ⟨z,rz,k,yy,kz⟩ := old.mp yes
      obtain ⟨m,rm⟩ := (an_group w).reversible.toProbeSum.total r c
      exact ⟨m,rm,k,yy,byz_sq_chain w hp kz (bv_add w hp (bv_equal w hp am_refl) eq rz rm)⟩
    rintro ⟨m,rm,k,yy,km⟩
    obtain ⟨z,rz⟩ := (an_group w).reversible.toProbeSum.total r d
    exact old.mpr ⟨z,rz,k,yy,byz_sq_chain w hp km
      (byz_sq_rev w hp (bv_add w hp (bv_equal w hp am_refl) eq rz rm))⟩
  exact (an_group w).cancel ((ag_rows w uv am_refl am_refl).mp ua) vb am_refl

/-- Pass the original grid bijection to the sum of columns. Both
    grids include the same single extra unit. -/
theorem byz_scale_grid (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hE : Whole Q e o E) (hd : Whole Q e o d)
    (scale : BXzScale Q e o A B E d u x v y t)
    (hu : rc_count Q e o u) (keep : ¬ CountDvd Q e o p u)
    (first : BYzTrace Q e o A p B a) : BYzTrace Q e o E p d a := by
  obtain ⟨n,left,na⟩ := first
  obtain ⟨i,grid,_,_⟩ := bu_count w hA hB hp
  obtain ⟨j,scaled,_,_⟩ := bu_count w hE hd hp
  have ij := bxz_grid w hA hB hE hd scale hu hp keep grid scaled
  obtain ⟨r,old,ri⟩ := byz_columns w hp hA hB grid
  obtain ⟨s,new,sj⟩ := byz_columns w hp hE hd scaled
  have ns := am_trans (byz_unique w (byz_col w hp hA hB) left old) (rc_injective w ri sj ij)
  exact ⟨s,new,(ag_rows w ns am_refl am_refl).mp na⟩

/-- For zero linear coefficient the same trace occurs at every
    nonzero sixth-power translate of the constant term. -/
theorem byz_scale_cube (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hB : Whole Q e o B)
    (hu : rc_count Q e o u) (up : Smaller Q e o u p) (nu : ¬ SameRow Q u o)
    (uv : hs_cube Q e o u v) (vv : am_mul Q e o v v t)
    (bt : am_mul Q e o B t d) (eq : BVAt Q e o p d c) (hc : rc_count Q e o c)
    (first : BYzTrace Q e o o p B a) (second : BYzTrace Q e o o p c b) :
    SameRow Q a b := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have keep : ¬ CountDvd Q e o p u := by
    intro pu
    have hit := (bcv_null w hp (.inl hu)).mpr (bhc_signed pu)
    exact nu (bv_unique w hp hu (rc_null am_refl) up ⟨p,hp.1,hp.2.1,(zero p).1⟩
      (bv_equal w hp am_refl) ⟨u,(zero u).1,hit⟩)
  obtain ⟨x,uu,ux⟩ := uv
  have hx := count_mul w hu hu uu
  have hv := count_mul w hu hx ux
  have ht := count_mul w hv hv vv
  obtain ⟨y,hy,xx⟩ := cd_mul w hx hx
  have hO : Whole Q e o o := .inl (rc_null am_refl)
  have scale : BXzScale Q e o o B o d u x v y t :=
    ⟨zr_whole w (.inl hu),nu,uu,ux,xx,vv,am_zero_right w (cd_axis w hy),
      aq_comm w bt (cd_axis w ht)⟩
  have scaled := byz_scale_grid w hp hO hB hO (whole_mul w hB (.inl ht) bt)
    scale hu keep first
  exact byz_trace_residue w hp hO (.inl hc) eq scaled second

#print axioms byz_trace_residue
#print axioms byz_scale_grid
#print axioms byz_scale_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
