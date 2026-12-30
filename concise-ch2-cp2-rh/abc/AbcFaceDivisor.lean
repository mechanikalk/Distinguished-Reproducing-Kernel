import AbcRightLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b c h n q r t u v z : X}

/-- For 1+b=c, if t lies in every prime image containing c,
    then c dividing r²q forces c to divide t²q. The radical divides
    bt, and both factors of b in (bt)²q cancel by coprimality. -/
theorem abc_face_divisor (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o e b c n r) (ht : rc_count Q e o t)
    (support : ∀ p, CountPrime Q e o p → CountDvd Q e o p c → CountDvd Q e o p t)
    (hq : rc_count Q e o q) (rr : am_mul Q e o r r v)
    (vq : am_mul Q e o v q z) (tt : am_mul Q e o t t u)
    (uq : am_mul Q e o u q h) (hit : CountDvd Q e o c z) : CountDvd Q e o c h := by
  obtain ⟨he,hb,_,nb,cop,sum,⟨_,eb,mc⟩,rad⟩ := point
  have hc := count_add w he hb sum
  have bc := (abc_support_coprime w he hb sum cop).2
  obtain ⟨x,hx,bt⟩ := cd_mul w hb ht
  have rx : CountDvd Q e o r x := by
    refine (rad.2 x hx).mpr ?_
    intro p hp np cover pn
    have prime := (count_image_prime w hp np).mpr cover
    rcases (abc_support_product w he hb hc eb mc prime).mp pn with pe|pb|pc
    · exact cd_trans w pe ⟨x,hx,am_one_left⟩
    · exact cd_trans w pb ⟨t,ht,bt⟩
    exact cd_trans w (support p prime pc) ⟨b,hb,aq_comm w bt (cd_axis w ht)⟩
  have hu := count_mul w ht ht tt
  have hh := count_mul w hu hq uq
  obtain ⟨d,hd,bb⟩ := cd_mul w hb hb
  obtain ⟨y,_,du⟩ := cd_mul w hd hu
  have xx := aq_quad w bb tt bt bt du
  obtain ⟨j,hj,bh⟩ := cd_mul w hb hh
  obtain ⟨k,_,bj⟩ := cd_mul w hb hj
  have yq := am_compose w du uq (am_compose w bb bh bj)
  have ck := cd_trans w hit (abc_dvd_product w (abc_dvd_product w rx rx rr xx)
    (cd_self w hq) vq yq)
  obtain ⟨_,_,prod⟩ := cd_mul w hb hc
  have cj := abc_dvd_cancel w nb prod bj (crt_product_dvd w hb hc prod bc ⟨j,hj,bj⟩ ck) hc
  exact abc_dvd_cancel w nb prod bh (crt_product_dvd w hb hc prod bc ⟨h,hh,bh⟩ cj) hc

#print axioms abc_face_divisor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
