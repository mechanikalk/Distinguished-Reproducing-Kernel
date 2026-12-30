import AbcSpanSource
import AbcSpanRoom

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

/-- Every positive sum supplies a scale independent of the radical.
    If d^d c^l ≤ h^d, this same scale satisfies the allowance. -/
theorem abc_span_ready (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hl : rc_count Q e o l)
    (ld : IntrinsicSum Q l e d) (hh : rc_count Q e o h)
    (dd' : rpow_at Q e o d d u) (cl : rpow_at Q e o c l v)
    (uv : am_mul Q e o u v m) (hd : rpow_at Q e o h d s)
    (ms : Within Q e o m s) : AbcPowerRoom Q e o a b c l d h := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have he := rc_succ hl ld
  have hm := count_mul w (abc_power_count w he dd') (abc_power_count w hc cl) uv
  have nm := aq_live w uv (abc_power_live w he (roc_live w hl ld) dd') (abc_power_live w hc nc cl)
  obtain ⟨x,_,ma⟩ := cd_mul w hm point.1
  obtain ⟨y,_,mb⟩ := cd_mul w hm point.2.1
  obtain ⟨z,_,mc⟩ := cd_mul w hm hc
  obtain ⟨p,ml,hp,_⟩ := abc_power w hm nm hl
  obtain ⟨j,md,_⟩ := abc_power w hm nm he
  obtain ⟨i,_,ps⟩ := cd_mul w hp (abc_power_count w hh hd)
  have pm := aq_comm w ((rpow_step w ml ld).mp md) (cd_axis w hp)
  exact ⟨m,m,x,y,z,j,p,s,i,hm,nm,hm,ma,mb,mc,
    abc_span_source w point.1 point.2.2.1 point.2.1 point.2.2.2.2.2.1 hl ld dd' cl uv ma mb mc,
    md,ml,hd,ps,abc_mul_mono w hp (abc_power_count w hh hd) (abc_within_self w p) ms pm ps⟩

variable {H F : X}

/-- A coefficient H at l gives a common factor F=dH per distinct
    prime. At least one prime occurs, so this covers the scale above. -/
theorem abc_span_forward (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hl : rc_count Q e o l)
    (ld : IntrinsicSum Q l e d) (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o)
    (bound : AbcEstimate Q e o c r l H) (dH : am_mul Q e o d H F)
    (len : CountLength Q e o r j) (Fj : rpow_at Q e o F j u) (ur : am_mul Q e o u r h) :
    AbcPowerRoom Q e o a b c l d h := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  have he := rc_succ hl ld
  have nd := roc_live w hl ld
  have hF := count_mul w he hH dH
  have nF := aq_live w dH nd nH
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have prime := abc_leg_two_prime w two
  have rad := point.2.2.2.2.2.2.2
  have tr := (rad.2 r hr).mp (cd_self w hr) t prime.1 prime.2.1
    ((count_image_prime w prime.1 prime.2.1).mp prime) (abc_two_hits w point two)
  have ej := abc_length_divides w prime.1 tr ((length_prime w).mpr prime) len
  have Fu := abc_index_power w hF nF ej (rpow_one w (cd_axis w hF)) Fj
  obtain ⟨A,dd',hA,_⟩ := abc_power w he nd he
  obtain ⟨B,Hd,hB,_⟩ := abc_power w hH nH he
  obtain ⟨C,_,AB⟩ := cd_mul w hA hB
  have Fd := (rpow_product w dH dd' Hd).mpr AB
  obtain ⟨P,_,AH⟩ := cd_mul w hA hH
  have PC := abc_mul_mono w hA hB (abc_within_self w A) (abc_radix_bound w nd hH nH Hd) AH AB
  have hu := abc_power_count w hF Fj
  obtain ⟨Q',_,ud,_⟩ := rpow_total w (cd_axis w hu) he
  have PQ := within_trans w PC (abc_power_mono w hF hu Fu Fd ud)
  obtain ⟨v,cl,hv,_⟩ := abc_power w hc nc hl
  obtain ⟨R,rd,hR,_⟩ := abc_power w hr nr he
  obtain ⟨Y,hY,HR⟩ := cd_mul w hH hR
  obtain ⟨m,_,Av⟩ := cd_mul w hA hv
  obtain ⟨N,_,AY⟩ := cd_mul w hA hY
  obtain ⟨s,_,QR⟩ := cd_mul w (abc_power_count w hu ud) hR
  have mN := abc_mul_mono w hA hY (abc_within_self w A) (bound v R Y ⟨cl,⟨d,ld,rd⟩,HR⟩) Av AY
  have Ns := abc_mul_mono w (count_mul w hA hH AH) hR PQ (abc_within_self w R)
    (am_compose w AH HR AY) QR
  exact abc_span_ready w point hl ld (count_mul w hu hr ur) dd' cl Av
    ((rpow_product w ur ud rd).mpr QR) (within_trans w mN Ns)

#print axioms abc_span_ready
#print axioms abc_span_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
