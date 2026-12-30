import OPFaceProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Divisibility on both sides of equal products is equality. -/
theorem op_face_match (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hr : rc_count Q e o r)
    (hs : rc_count Q e o s) (nn : ¬ SameRow Q n o)
    (pq : am_mul Q e o p q n) (rs : am_mul Q e o r s n)
    (pr : CountDvd Q e o p r) (qs : CountDvd Q e o q s) :
    SameRow Q r p ∧ SameRow Q s q := by
  have np : ¬ SameRow Q p o := fun po => nn ((am_zero w pq).mpr (.inl po))
  have nq : ¬ SameRow Q q o := fun qo => nn ((am_zero w pq).mpr (.inr qo))
  obtain ⟨j,_,qr⟩ := cd_mul w hq hr
  have jn := op_pair_dvd w hr hr qs (cd_self w hr) qr (aq_comm w rs (cd_axis w hs))
  have rp := cd_antisymm w (op_unscale w nq hr qr (aq_comm w pq (cd_axis w hq)) jn) pr
  exact ⟨rp,(am_cancel w np (am_move w rs rp am_refl am_refl) pq).mpr am_refl⟩

/-- Given a split, lift the first factor on the unit column and
    reverse only its cofactor. The two faces read the prescribed
    split at the resulting point, including for repeated factors. -/
theorem op_face_realize (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q) (pq : am_mul Q e o p q n) :
    ∃ u, Gaussian Q e o i u ∧ NormAt Q e o u n ∧
      OPFaceRead Q e o i z u p ∧ OPFaceRead Q e o i t u q := by
  have one : Whole Q e o e := .inl (count_one w)
  have ie := am_one_right w (turn_axis w hi)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  have nn := roc_live w (count_mul w hx hx xx) ae
  have np : ¬ SameRow Q p o := fun po => nn ((am_zero w pq).mpr (.inl po))
  obtain ⟨g,gen⟩ := row_euclidean_generator w hi (gaussian_real w hi (.inl hp)) hz
  have gp := op_lift w hi hx xi zn hp gen ⟨q,hq,pq⟩
  obtain ⟨k,hk,gk⟩ := id gen.2.2.1
  obtain ⟨b,kb,_⟩ := gaussian_norm w hi hk
  have kq := row_norm_transport w kb ((am_cancel w np (norm_mul w gp kb gk zn) pq).mpr am_refl)
  obtain ⟨h,_,kh,_,_⟩ := am_star_total w (gaussian_axis w hk)
  have hh := gaussian_star w hi hk kh
  have hn := op_face_norm_star w kq kh
  have ht := divides_star w hi (show Divides Q e o i k z from
    ⟨g,gen.1,aq_comm w gk (gaussian_axis w hk)⟩) kh zt
  obtain ⟨u,gh,_⟩ := am_total w (gaussian_axis w gen.1) h
  have hu := gaussian_mul w hi gen.1 hh gh
  obtain ⟨l,ul,_⟩ := gaussian_norm w hi hu
  have un := row_norm_transport w ul (am_congr w (norm_mul w gp hn gh ul) pq am_refl am_refl)
  obtain ⟨r,hr,c,first,cr⟩ := op_face_read w hi hz hu
  obtain ⟨s,hs,v,second,vs⟩ := op_face_read w hi (gaussian_star w hi hz zt) hu
  have rs := op_face_product w hi two hx xx ae dx xi zt hu un ⟨c,first,cr⟩ ⟨v,second,vs⟩
  have pr := op_norm_dvd w hi (common_greatest w hi first ⟨h,hh,gh⟩ gen.2.2.1) gp cr
  have qs := op_norm_dvd w hi (common_greatest w hi second
    ⟨g,gen.1,aq_comm w gh (gaussian_axis w hh)⟩ ht) hn vs
  obtain ⟨rp,sq⟩ := op_face_match w hq hr hs nn pq rs pr qs
  exact ⟨u,hu,un,⟨c,first,row_norm_transport w cr rp⟩,v,second,row_norm_transport w vs sq⟩

#print axioms op_face_match
#print axioms op_face_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
