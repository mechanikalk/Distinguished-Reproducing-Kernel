import AbcLiftCost
import AbcRaisedData

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h f' k l j H a b c n r t d x y z m s q R u g A B v V X' Y' Z' : X}

/-- A strict larger summand b gives both b ≥ 2 and c ≤ 2b.
    The resulting bound for (cd)^l uses just b^d ≤ z. -/
theorem abc_lift_height_cost (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (four : am_mul Q e o h h f')
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (fl : am_mul Q e o f' l j) (jl : rpow_at Q e o j l H)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (hb : rc_count Q e o b)
    (ab : Smaller Q e o a b) (sum : IntrinsicSum Q a b c)
    (ld : Within Q e o l d) (bd : rpow_at Q e o b d y)
    (hz : rc_count Q e o z) (yz : Within Q e o y z)
    (cd' : am_mul Q e o c d v) (vl : rpow_at Q e o v l V)
    (hH : rc_count Q e o H) (Hz : am_mul Q e o H z R) : Within Q e o V R := by
  obtain ⟨i,hi,ie⟩ := (rc_cases ha).resolve_left na
  have eb := abc_smooth_above w (count_one w) hb ⟨i,hi,an_swap w ie⟩ ab
  obtain ⟨p,hp,_,ap⟩ := ab
  obtain ⟨W,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  have cW := abc_slope_add w ⟨p,hp,ap⟩ (abc_within_self w b) sum bb
  obtain ⟨T,_,Hy⟩ := cd_mul w hH (abc_power_count w hb bd)
  have VT := abc_lift_cost w two four hl nl fl jl (rpow_count bd) ld hb
    (abc_occurrence_succ w eb two) bb (count_add w ha hb sum) cW cd' vl bd Hy
  exact within_trans w VT (abc_mul_mono w hH hz (abc_within_self w H) yz Hy Hz)

/-- Raising z ≤ vs to l and using v^l ≤ Hz leaves one common
    positive factor z. Cancelling it gives the estimate at k. -/
theorem abc_lift_height_cancel (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o) (hs : rc_count Q e o s)
    (hv : rc_count Q e o v) (vs : am_mul Q e o v s u) (zu : Within Q e o z u)
    (vl : rpow_at Q e o v l V) (hH : rc_count Q e o H)
    (Hz : am_mul Q e o H z R) (VR : Within Q e o V R)
    (kl : IntrinsicSum Q k e l) (zk : rpow_at Q e o z k X')
    (sl : rpow_at Q e o s l Y') (HY : am_mul Q e o H Y' Z') : Within Q e o X' Z' := by
  have hX := abc_power_count w hz zk
  have hY := abc_power_count w hs sl
  have hZ := count_mul w hH hY HY
  have hV := abc_power_count w hv vl
  obtain ⟨U,_,zX⟩ := cd_mul w hz hX
  obtain ⟨L,_,VY⟩ := cd_mul w hV hY
  obtain ⟨T,_,zZ⟩ := cd_mul w hz hZ
  have RY := am_compose w (aq_comm w Hz (cd_axis w hz)) HY zZ
  have UL := abc_power_mono w hz (count_mul w hv hs vs) zu (rpow_succ zk kl zX)
    ((rpow_product w vs vl sl).mpr VY)
  have LT := abc_mul_mono w hV hY VR (abc_within_self w Y') VY RY
  exact (abc_order w hX hZ).resolve_right fun ZX =>
    read_no_back w ((abc_dilate w hZ hX hz nz zZ zX).mp ZX) (within_trans w UL LT)

/-- If g ≤ Nrd then z ≤ (Ncd)s. Raising the new factor to l
    costs N^l, so (4l)^l N^l works at k = l−1 for all d ≥ l. -/
theorem abc_lift_height (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (four : am_mul Q e o h h f')
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l)
    (fl : am_mul Q e o f' l j) (jl : rpow_at Q e o j l H)
    {N I O : X} (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o)
    (Nl : rpow_at Q e o N l I) (HI : am_mul Q e o H I O)
    (point : AbcPoint Q e o a b c n r)
    (data : AbcRaisedData Q e o a b c r t d x y z m s q R u g A B v V)
    {W U' : X} (ld : Within Q e o l d) (rd : am_mul Q e o r d W)
    (NW : am_mul Q e o N W U') (gd : Within Q e o g U')
    (read : AbcReading Q e o z s k O X' Y' Z') : Within Q e o X' Z' := by
  obtain ⟨ad,bd,next,_,_,cq,_,hu,ru,_,ug,_⟩ := data
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w point
  obtain ⟨hz,nz,_,_,hs,ns,_⟩ := abc_positive w next
  obtain ⟨zk,⟨i,ki,si⟩,OY⟩ := read
  have sl := rpow_move w si am_refl ((an_group w).single ki kl) am_refl
  have hl := rc_succ hk kl
  have nl := roc_live w hk kl
  have ph := abc_leg_two_prime w two
  have hj := count_mul w (count_mul w ph.1 ph.1 four) hl fl
  have nj := aq_live w fl (aq_live w four ph.2.1 ph.2.1) nl
  have hH := abc_power_count w hj jl
  have nH := abc_power_live w hj nj jl
  have hI := abc_power_count w hN Nl
  have hO := count_mul w hH hI HI
  have nO := aq_live w HI nH (abc_power_live w hN nN Nl)
  have hY := abc_power_count w hs sl
  rcases abc_order w (abc_power_count w hz zk) hY with XY|YX
  · exact within_trans w XY (divisor_within w hY (aq_live w OY nO (abc_power_live w hs ns sl))
      ⟨O,hO,aq_comm w OY (cd_axis w hY)⟩)
  have diff := abc_smooth_reach w next kl zk sl YX
  have ne : ¬ SameRow Q a b := fun ab => diff (rpow_congr w ad bd ab am_refl)
  have hd := rpow_count ad
  obtain ⟨C,hC,cd'⟩ := cd_mul w hc hd
  obtain ⟨L,_,CL,_⟩ := rpow_total w (cd_axis w hC) hl
  obtain ⟨T,hT,Hz⟩ := cd_mul w hH hz
  obtain ⟨S,hS,sd⟩ := cd_mul w hs hd
  obtain ⟨U,hU,cS⟩ := cd_mul w hc hS
  have hW := count_mul w hr hd rd
  obtain ⟨L',_,uW⟩ := cd_mul w hu hW
  have uS := am_move w uW am_refl am_refl
    (am_rev (am_assoc w (aq_comm w ru (cd_axis w hu)) rd sd uW))
  obtain ⟨J,hJ,NS⟩ := cd_mul w hN hS
  have uJ := aq_comm w (am_compose w NW (aq_comm w uS (cd_axis w hW)) NS) (cd_axis w hu)
  have qJ := abc_mul_mono w hu (count_mul w hN hW NW) (abc_within_self w u) gd ug uJ
  obtain ⟨K,_,NU⟩ := cd_mul w hN hU
  have cJ := aq_comm w (am_compose w NS (aq_comm w cS (cd_axis w hS)) NU) (cd_axis w hc)
  have zK := abc_mul_mono w hc hJ (abc_within_self w c) qJ cq cJ
  have Cs := am_compose w cd' (aq_comm w sd (cd_axis w hd)) cS
  obtain ⟨F,hF,NC⟩ := cd_mul w hN hC
  have Fs := am_compose w NC Cs NU
  obtain ⟨G,_,IL⟩ := cd_mul w hI (abc_power_count w hC CL)
  have Fl := (rpow_product w NC Nl CL).mpr IL
  obtain ⟨E,_,IT⟩ := cd_mul w hI hT
  have Oz := am_compose w (aq_comm w HI (cd_axis w hI)) Hz IT
  refine abc_lift_height_cancel w hz nz hs hF Fs zK Fl hO Oz
    (abc_mul_mono w hI hT (abc_within_self w I) ?_ IL IT) kl zk sl OY
  obtain ⟨ha,hb,na,nb,_,sum,_⟩ := point
  obtain ⟨hx,hy,_,_,_,xy,_⟩ := next
  rcases abc_order w ha hb with ab|ba
  · have lt := (abc_order w hb ha).resolve_left fun ba => ne (count_bound_antisymm w ab ba)
    exact abc_lift_height_cost w two four hl nl fl jl ha na hb lt sum ld bd hz
      ⟨x,hx,an_swap w xy⟩ cd' CL hH Hz
  exact abc_lift_height_cost w two four hl nl fl jl hb nb ha ba (an_swap w sum) ld ad hz
    ⟨y,hy,xy⟩ cd' CL hH Hz

#print axioms abc_lift_height_cost
#print axioms abc_lift_height_cancel
#print axioms abc_lift_height
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
