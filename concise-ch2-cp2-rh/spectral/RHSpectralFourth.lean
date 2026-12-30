import RHSpectralSigns


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C U V W : X × X} {R S T Z : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ u₃ u₄ : ι → X}

/-- Three orthogonal homogeneous vectors of nonzero norm span the
    carrier. A fourth vector orthogonal to them has zero norm, even
    without a chosen basis for any operator on the packet. -/
theorem spectral_fourth (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A A i) (bb : hs_form Q e o sign B B j)
    (cc : hs_form Q e o sign C C k)
    (ab : hs_form Q e o sign A B o) (ac : hs_form Q e o sign A C o)
    (bc : hs_form Q e o sign B C o)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o)
    (au : hs_form Q e o sign A U o) (bu : hs_form Q e o sign B U o)
    (cu : hs_form Q e o sign C U o) : hs_form Q e o sign U U o := by
  have frame : hs_frame Q e o sign A B C :=
    ⟨fun h => ni (hs_unique w aa h),fun h => nj (hs_unique w bb h),
      fun h => nk (hs_unique w cc h),ab,ac,bc⟩
  obtain ⟨p,q⟩ := hs_frame_zero (U:=U) w frame (hs_swap w au am_star_zero)
    (hs_swap w bu am_star_zero) (hs_swap w cu am_star_zero)
  have ru := (hs_args w au).2
  obtain ⟨_,h⟩ := hs_total w sign ru ru U.2 U.2
  exact hs_first w h (am_move w am_zero_left am_refl am_refl (am_rev p))
    (am_move w am_zero_left am_refl am_refl (am_rev q)) am_zero_left

theorem spectral_four (w : rw_marked Q e o f M D P)
    (aa : GramEntry Q e o sign A A i) (bb : GramEntry Q e o sign B B j)
    (cc : GramEntry Q e o sign C C k) (uu : GramEntry Q e o sign U U l)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o)
    (ab : hs_form Q e o sign A B o) (ac : hs_form Q e o sign A C o)
    (bc : hs_form Q e o sign B C o) (au : hs_form Q e o sign A U o)
    (bu : hs_form Q e o sign B U o) (cu : hs_form Q e o sign C U o) :
    SameRow Q l o := by
  obtain ⟨_,xx,xi⟩ := aa
  obtain ⟨_,yy,yj⟩ := bb
  obtain ⟨_,zz,zk⟩ := cc
  obtain ⟨_,vu,vl⟩ := uu
  exact (hs_sign_zero w vl).mpr ((hs_zero w vu).mpr (spectral_fourth w xx yy zz ab ac bc
    (fun h => ni ((hs_sign_zero w xi).mpr h)) (fun h => nj ((hs_sign_zero w yj).mpr h))
    (fun h => nk ((hs_sign_zero w zk).mpr h)) au bu cu))

#print axioms spectral_fourth
#print axioms spectral_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
