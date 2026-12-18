import RHSignedMinor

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

variable {sign : Bool} {g h : X}

/-- Measure the two radial spreads and use their product to undo the
    normalization of the quadrance between x and y. -/
def RadialGram (Q : X → X → Prop) (e o : X) (sign : Bool) (x y d : X) : Prop :=
  ∃ q t a i b j k, hs_read Q e o sign e x e y q t ∧
    hs_read Q e o sign e x e o a i ∧ hs_read Q e o sign e y e o b j ∧
    am_mul Q e o i j k ∧ am_mul Q e o d k q

/-- The spread is the mixed product divided by the diagonal product. -/
theorem read_products (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign e x e x i) (yy : hs_pair Q e o sign e y e y j)
    (xy : hs_pair Q e o sign e x e y a) (yx : hs_pair Q e o sign e y e x b)
    (ij : am_mul Q e o i j r) (ab : am_mul Q e o a b s)
    (read : hs_read Q e o sign e x e y q t) :
    (¬ SameRow Q r o) ∧ am_mul Q e o t r s ∧ IntrinsicSum Q q t e := by
  obtain ⟨_,_,_,_,_,_,xx',yy',xy',yx',ij',ab',nz,div,qt⟩ := read
  have same := am_congr w ij' ij (hs_unique w xx' xx) (hs_unique w yy' yy)
  have other := am_congr w ab' ab (hs_unique w xy' xy) (hs_unique w yx' yx)
  have ts := (hs_div_exact w (am_closed w ij' (hs_axis w yy')) nz).mp div
  exact ⟨fun h => nz (am_trans same h),am_move w ts am_refl same other,qt⟩

theorem radial_origin (w : rw_marked Q e o f M D P) (sign : Bool) (x : X) :
    hs_pair Q e o sign e x e o e ∧ hs_pair Q e o sign e o e x e := by
  obtain ⟨b,ob⟩ := hs_sign_total w sign o
  have eb := (rc_add_zero w ((hs_sign_zero w ob).mpr am_refl) (x := e) (y := e)).mpr am_refl
  exact ⟨(hs_affine w).mpr ⟨o,b,ap_null w (ra_origin w) x,ob,eb⟩,
    (hs_affine w).mpr ⟨o,b,ap_zero w x,ob,eb⟩⟩

/-- Either sign gives unit numerator at the origin. -/
theorem radial_inverse (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign e x e x i) (read : hs_read Q e o sign e x e o q t) :
    am_mul Q e o t i e := by
  obtain ⟨xo,ox⟩ := radial_origin w sign x
  exact (read_products w xx (radial_origin w sign o).1 xo ox
    (am_one_right w (hs_axis w xx)) am_one_left read).2.1

theorem radial_exists (w : rw_marked Q e o f M D P)
    (live : ¬ hs_pair Q e o sign e x e x o) : ∃ a u, hs_read Q e o sign e x e o a u :=
  (hs_domain w am_unit am_unit).mpr
    ⟨live,fun h => am_one_live w (hs_unique w (radial_origin w sign o).1 h)⟩

/-- The three measured pairs determine the signed Gram determinant
    exactly on the non-null domain of the original projective reading. -/
theorem radial_gram_iff (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign e x e x i) (yy : hs_pair Q e o sign e y e y j)
    (xy : hs_pair Q e o sign e x e y a) (yx : hs_pair Q e o sign e y e x b)
    (ij : am_mul Q e o i j r) (ab : am_mul Q e o a b s) :
    RadialGram Q e o sign x y d ↔ (¬ SameRow Q r o) ∧ IntrinsicSum Q s d r := by
  have group := an_group w
  constructor
  · rintro ⟨q,t,_,u,_,v,k,read,one,two,uv,dk⟩
    obtain ⟨nr,ts,qt⟩ := read_products w xx yy xy yx ij ab read
    have kr := aq_quad w (radial_inverse w xx one) (radial_inverse w yy two) uv ij am_one_left
    have qr := am_compose w dk kr (am_one_right w (ad_axis w dk))
    exact ⟨nr,ad_right w group (an_swap w qt) ts qr am_one_left⟩
  rintro ⟨nr,sd⟩
  have nx := fun h => nr ((am_zero w ij).mpr (.inl ((hs_zero w xx).mpr h)))
  have ny := fun h => nr ((am_zero w ij).mpr (.inr ((hs_zero w yy).mpr h)))
  obtain ⟨q,t,read⟩ := (hs_domain w am_unit am_unit).mpr ⟨nx,ny⟩
  obtain ⟨c,u,one⟩ := radial_exists w nx
  obtain ⟨l,v,two⟩ := radial_exists w ny
  have ui := radial_inverse w xx one
  have vj := radial_inverse w yy two
  obtain ⟨k,uv,_⟩ := am_total w (ad_axis w ui) v
  have kr := aq_quad w ui vj uv ij am_one_left
  obtain ⟨_,ts,qt⟩ := read_products w xx yy xy yx ij ab read
  have rq := az_diff_axis w (ad_axis w ts) am_unit (an_swap w qt)
  obtain ⟨_,qr,_⟩ := am_total w rq r
  have eq := group.cancel (ad_right w group (an_swap w qt) ts qr am_one_left) sd am_refl
  have dk := am_compose w (am_move w qr am_refl am_refl eq) (am_reverse w kr) (am_one_right w rq)
  exact ⟨q,t,c,u,l,v,k,read,one,two,uv,dk⟩

#print axioms read_products
#print axioms radial_origin
#print axioms radial_inverse
#print axioms radial_exists
#print axioms radial_gram_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
