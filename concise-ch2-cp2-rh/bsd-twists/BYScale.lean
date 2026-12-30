import BXReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c d i n p q r u x T : X}
variable {K L : X → X → X → Prop}

/-- Scaling the abscissa and the offset by u multiplies the product
    of distance and trace by u³. This tests every ordinate, even when
    the scale or the original distance is blank. -/
theorem by_scale (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u) (un : am_mul Q e o u n d)
    (rx : ZRational Q e o x) (ux : am_mul Q e o u x a)
    (xr : IntrinsicSum Q x n r) (read : BPTrace Q e o K L i p x T) :
    ∃ l h b, hs_cube Q e o u l ∧ am_mul Q e o r T h ∧ am_mul Q e o l h b ∧
      (∀ y, FibrePoint Q e o c a y ↔ am_mul Q e o y y b) := by
  obtain ⟨v,ev,trace⟩ := read
  have ax := zr_axis w rx
  have an' := (norm_pair_axis w pn).1
  obtain ⟨z,vv,_⟩ := am_total w (az_diff_axis w am_unit ax ev) v
  have qz := (hj_trace w kc lc hi hp pn vv en).mp trace
  obtain ⟨k,xk,_⟩ := denominator_cube w ax
  obtain ⟨j,nj,_⟩ := denominator_cube w an'
  obtain ⟨h,rT,_⟩ := am_total w (an_sum_axis w ax an' xr) T
  have kj := bsd_factor w two (an_swap w en) nj ev xr xk vv qz rT
  obtain ⟨l,ul,rl⟩ := denominator_cube w (zr_axis w hu)
  obtain ⟨m,lk,_⟩ := am_total w rl k
  obtain ⟨s,lj,_⟩ := am_total w rl j
  obtain ⟨b,lh,_⟩ := am_total w rl h
  obtain ⟨_,dd,ds⟩ := hs_cube_product w ul nj un lj
  obtain ⟨_,dd',dc⟩ := cube
  have sc := am_congr w ds dc am_refl (am_congr w dd dd' am_refl am_refl)
  have mc := ag_distrib w kj lk (am_move w lj am_refl am_refl sc) lh
  exact ⟨l,h,b,ul,rT,lh,fun _ => bsd_pullback w (hs_cube_product w ul xk ux lk) mc⟩

#print axioms by_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
