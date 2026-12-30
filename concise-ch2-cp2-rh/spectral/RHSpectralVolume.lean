import RHSpectralMixed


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

/-- The determinant of a diagonal three-column matrix on the axis. -/
theorem spectral_diagonal (w : rw_marked Q e o f M D P)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (ij : am_mul Q e o i j t) (kt : am_mul Q e o k t r) :
    hp_det Q e o (i,o,o) (o,j,o) (o,o,k) r := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨⟨ri,am_null w,am_null w⟩,⟨am_null w,rj,am_null w⟩,⟨am_null w,am_null w,rk⟩,
    (o,o,t),⟨⟨o,o,am_zero_left,am_zero_left,(zero o).1⟩,
      ⟨o,o,am_zero_left,am_zero_right w ri,(zero o).1⟩,
      ⟨t,o,ij,am_zero_left,(zero t).1⟩⟩,
    o,o,r,r,am_zero_left,am_zero_left,kt,(zero r).1,(zero r).1⟩

/-- For three orthogonal homogeneous vectors the product of the three
    signed diagonal entries is the norm of their coordinate determinant.
    The internal sign false has two negative coordinate directions. -/
theorem spectral_volume (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A A i) (bb : hs_form Q e o sign B B j)
    (cc : hs_form Q e o sign C C k)
    (ab : hs_form Q e o sign A B o) (ac : hs_form Q e o sign A C o)
    (bc : hs_form Q e o sign B C o)
    (ax : hp_coords Q e o f (A.1,a,b) A.2)
    (by' : hp_coords Q e o f (B.1,c,d) B.2)
    (cz : hp_coords Q e o f (C.1,x,y) C.2)
    (vol : hp_det Q e o (A.1,a,b) (B.1,c,d) (C.1,x,y) z)
    (zm : am_star Q e o z m) (ij : am_mul Q e o i j t) (kt : am_mul Q e o k t r) :
    am_mul Q e o z m r := by
  have ba := hs_swap w ab am_star_zero
  have ca := hs_swap w ac am_star_zero
  have cb := hs_swap w bc am_star_zero
  exact (hp_gram_det (sign:=sign) (I:=(i,o,o)) (J:=(o,j,o)) (N:=(o,o,k))
    w ax by' cz vol zm ⟨aa,ab,ac⟩ ⟨ba,bb,bc⟩ ⟨ca,cb,cc⟩).mp
    (spectral_diagonal w (hs_axis w aa) (hs_axis w bb) (hs_axis w cc) ij kt)

/-- The product bound also holds when some of the vectors vanish. -/
theorem spectral_product (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A A i) (bb : hs_form Q e o sign B B j)
    (cc : hs_form Q e o sign C C k)
    (ab : hs_form Q e o sign A B o) (ac : hs_form Q e o sign A C o)
    (bc : hs_form Q e o sign B C o)
    (ij : am_mul Q e o i j t) (kt : am_mul Q e o k t r) :
    ro_real_square Q e o r := by
  obtain ⟨_,_,ax⟩ := hp_resolve w (hs_args w aa).1 A.2
  obtain ⟨_,_,by'⟩ := hp_resolve w (hs_args w bb).1 B.2
  obtain ⟨_,_,cz⟩ := hp_resolve w (hs_args w cc).1 C.2
  obtain ⟨_,vol⟩ := hp_det_total w ax.1 by'.1 cz.1
  obtain ⟨_,_,zm,_⟩ := am_star_total w (hp_det_axis w vol)
  exact rr_norm w zm (spectral_volume w aa bb cc ab ac bc ax by' cz vol zm ij kt)

#print axioms spectral_diagonal
#print axioms spectral_volume
#print axioms spectral_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
