import AbcLiftStep
import AbcOddPowerDivides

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

variable {T : X}

/-- Two observations on the same pair. The even sum and the next odd
    quotient use the same power of T modulo h = c². -/
def AbcLiftTrace (Q : X → X → Prop) (e o a b c h T l i : X) : Prop :=
  ∃ t d A B s x y z q v u m, IntrinsicSum Q i i t ∧ IntrinsicSum Q t e d ∧
    rpow_at Q e o a t A ∧ rpow_at Q e o b t B ∧ IntrinsicSum Q A B s ∧
    am_mul Q e o a A x ∧ am_mul Q e o b B y ∧ IntrinsicSum Q x y z ∧
    rc_count Q e o q ∧ am_mul Q e o c q z ∧ rpow_at Q e o T i v ∧
    am_mul Q e o l v u ∧ am_mul Q e o d v m ∧
    CongruentCount Q e o h s u ∧ CongruentCount Q e o h q m

theorem abc_lift_trace (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c)
    (nc : ¬ SameRow Q c o) (prod : am_mul Q e o a b p)
    (cc : am_mul Q e o c c h) (hT : rc_count Q e o T) (pT : IntrinsicSum Q p T h)
    (two : IntrinsicSum Q e e l) (hi : rc_count Q e o i) :
    AbcLiftTrace Q e o a b c h T l i := by
  have hc := count_add w ha hb ab
  have hh := count_mul w hc hc cc
  have nh := aq_live w cc nc nc
  have hp := count_mul w ha hb prod
  have hl := rc_succ (count_one w) two
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  refine rc_induct hi (AbcLiftTrace Q e o a b c h T l) ?_ ?_
  · intro j jo
    exact ⟨o,e,e,e,l,a,b,c,e,e,l,e,(ag_rows w jo jo am_refl).mpr (zero o).1,
      (zero e).1,rpow_zero (cd_axis w ha),rpow_zero (cd_axis w hb),two,
      am_one_right w (cd_axis w ha),am_one_right w (cd_axis w hb),ab,count_one w,
      am_one_right w (cd_axis w hc),(rpow_zero_iff w (cd_axis w hT) jo).mpr am_refl,
      am_one_right w (cd_axis w hl),am_one_left,residue_of_row w hh nh hl am_refl,
      residue_of_row w hh nh (count_one w) am_refl⟩
  rintro j J hj ⟨t,d,A,B,s,x,y,z,q,v,u,m,jj,td,aA,bB,AB,Ax,By,xy,hq,cq,Tv,lv,dv,su,qm⟩ jJ
  have ht := count_add w hj hj jj
  have hd := rc_succ ht td
  have hA := abc_power_count w ha aA
  have hB := abc_power_count w hb bB
  have hx := count_mul w ha hA Ax
  have hy := count_mul w hb hB By
  obtain ⟨k,dk⟩ := plus d e
  obtain ⟨L,kL⟩ := plus k e
  have tl := (rc_add_step w two td).mpr dk
  have JJ := raq_medial w jj two jJ jJ tl
  have dl := (rc_add_step w two dk).mpr kL
  obtain ⟨U,hU,xU⟩ := cd_mul w ha hx
  obtain ⟨V,hV,yV⟩ := cd_mul w hb hy
  obtain ⟨S,UV⟩ := plus U V
  have hS := count_add w hU hV UV
  obtain ⟨a',_,Ua⟩ := cd_mul w ha hU
  obtain ⟨b',_,Vb⟩ := cd_mul w hb hV
  obtain ⟨Z,new⟩ := plus a' b'
  have aU := rpow_succ (rpow_succ aA td Ax) dk xU
  have bV := rpow_succ (rpow_succ bB td By) dk yV
  obtain ⟨Q',hQ,cQ⟩ := abc_odd_power_divides w ha hb ab (rc_succ hj jJ) JJ kL
    (rpow_succ aU kL Ua) (rpow_succ bV kL Vb) new
  obtain ⟨R,_,ps⟩ := cd_mul w hp (count_add w hA hB AB)
  obtain ⟨I,_,cz⟩ := cd_mul w hc (count_add w hx hy xy)
  obtain ⟨K,hK,pq⟩ := cd_mul w hp hq
  obtain ⟨F,_,cK⟩ := cd_mul w hc hK
  obtain ⟨G,_,cS⟩ := cd_mul w hc hS
  have SR := abc_lift_step w ha hb ab prod hA hB AB Ax By xy xU yV UV ps cz
  obtain ⟨R',_,cp⟩ := cd_mul w hc hp
  have pz := az_exchange w cp (aq_comm w cp (cd_axis w hp)) pq cq cK
  have ZF := abc_lift_step w ha hb ab prod hx hy xy xU yV UV Ua Vb new pz cS
  obtain ⟨N,QK⟩ := plus Q' K
  obtain ⟨O,_,cN⟩ := cd_mul w hc (count_add w hQ hK QK)
  have NS := (am_cancel w nc cN cS).mpr (group.single (ag_distrib w QK cQ cK cN) ZF)
  obtain ⟨W,hW,TW⟩ := cd_mul w hT (abc_power_count w hT Tv)
  obtain ⟨D',_,lW⟩ := cd_mul w hl hW
  obtain ⟨E,_,dW⟩ := cd_mul w hd hW
  obtain ⟨M',_,LW⟩ := cd_mul w (rc_succ (rc_succ hd dk) kL) hW
  obtain ⟨U',_,lT⟩ := cd_mul w hl hT
  obtain ⟨V',_,dT⟩ := cd_mul w hd hT
  have Tu := az_exchange w lT (aq_comm w lT (cd_axis w hT)) TW lv lW
  have Tm := az_exchange w dT (aq_comm w dT (cd_axis w hT)) TW dv dW
  have Io := residue_symm (residue_add_multiple w (rc_null am_refl) hh nh hq
    (am_compose w cc cq cz) (zero I).1)
  have SD := abc_lift_shift w hh nh hS hT pT ps SR su Io Tu (zero D').1
  have QM := abc_lift_shift w hh nh hQ hT pT pq
    ((ag_rows w am_refl am_refl NS).mp QK) qm SD Tm
    (an_swap w (ad_right w group dl dW lW LW))
  exact ⟨k,L,U,V,S,a',b',Z,Q',W,D',M',JJ,kL,aU,bV,UV,Ua,Vb,new,hQ,cQ,
    rpow_succ Tv jJ TW,lW,LW,SD,QM⟩

#print axioms AbcLiftTrace
#print axioms abc_lift_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
