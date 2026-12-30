import BPoTangentScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n j b L C y Y H p m u h R : X}

/-- Clear the tangent equation with the same square and cube of b.
    The even multiplier g = 4 b³y² satisfies g (b m²) = (b² h)². -/
theorem bpo_tangent_clear (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (nn : am_mul Q e o n n j) (bb : am_mul Q e o b b L) (bL : am_mul Q e o b L C)
    (yy : am_mul Q e o y y Y) (CY : am_mul Q e o C Y H) (hH : Whole Q e o H)
    (yp : IntrinsicSum Q y y p) (mp : am_mul Q e o m p h)
    (mm : am_mul Q e o m m u) (Lh : am_mul Q e o L h R) :
    ∃ g v t, Whole Q e o g ∧ BPEven Q e o n g ∧ am_mul Q e o j H g ∧ am_mul Q e o b u v ∧
      am_mul Q e o g v t ∧ am_mul Q e o R R t := by
  have hj := count_mul w prime.1 prime.1 nn
  have rj := cd_axis w hj
  have rb := ad_axis w bb
  obtain ⟨g,jH,_⟩ := am_total w rj H
  have hg := whole_mul w (.inl hj) hH jH
  have eg := bp_even_times w ⟨n,.inl prime.1,nn⟩ hH jH
  obtain ⟨D,jY,_⟩ := am_total w rj Y
  have pp := rr_square_product w nn yy ((ri_double w two).mpr yp) jY
  have CD := packet_commute w jY CY jH
  obtain ⟨T,Du,_⟩ := am_total w (am_closed w jY (am_closed w yy (ad_axis w yy))) u
  have hh := rr_square_product w pp mm (aq_comm w mp (ad_axis w pp)) Du
  obtain ⟨v,bu,_⟩ := am_total w rb u
  obtain ⟨t,gv,_⟩ := am_total w (am_star_axis w (whole_real w hg)) v
  obtain ⟨_,Cb,_⟩ := am_total w (ad_axis w CY) b
  have LL := am_compose w bb bL (aq_comm w Cb rb)
  exact ⟨g,v,t,hg,eg,jH,bu,gv,rr_square_product w LL hh Lh (aq_quad w CD bu Cb Du gv)⟩

#print axioms bpo_tangent_clear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
