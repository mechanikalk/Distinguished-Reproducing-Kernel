import RHZonalInterval
import RHZonalSequence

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

/-- Product of count-valued factors F(i) over 0 ≤ i < j.
    The empty product is one. Each step uses the old count as the index. -/
def ZProduct (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (j a : X) :=
  ∀ H : X → X → Prop, H o e →
    (∀ i k x t y, rc_count Q e o i → IntrinsicSum Q i e k →
      rc_count Q e o t → F i t → am_mul Q e o t x y → H i x → H k y) → H j a

variable {F : X → X → Prop}

theorem zproduct_empty : ZProduct Q e o F o e := fun _ start _ => start

theorem zproduct_next (old : ZProduct Q e o F j a) (hj : rc_count Q e o j)
    (jk : IntrinsicSum Q j e k) (ht : rc_count Q e o t)
    (factor : F j t) (ta : am_mul Q e o t a b) : ZProduct Q e o F k b :=
  fun H start next => next j k a t b hj jk ht factor ta (old H start next)

/-- With l=n(n+2), the coefficient equation is
    (j+1)(j+2)b = (−1)(n−j)(n+2+j)a. The step at j=n is included. -/
theorem zstep_factors (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hn : rc_count Q e o n) (label : ZLabel Q e o n l)
    (step : ZStep Q e o l j k a b) (le : Within Q e o j n) (neg : IntrinsicSum Q e m o) :
    ∃ d i z p r g q u v, rc_count Q e o d ∧ IntrinsicSum Q j d n ∧
      IntrinsicSum Q n e i ∧ IntrinsicSum Q i e z ∧ IntrinsicSum Q j z p ∧
      IntrinsicSum Q j e k ∧ IntrinsicSum Q k e r ∧
      am_mul Q e o d p g ∧ am_mul Q e o m g q ∧ am_mul Q e o q a u ∧
      am_mul Q e o k r v ∧ am_mul Q e o v b u := by
  obtain ⟨r,t,q,u,v,jk,kr,jr,lq,qa,prod,vb⟩ := step
  obtain ⟨d,hd,jd⟩ := le
  have localLabel : ZLabel Q e o j t := ⟨k,r,jk,kr,jr⟩
  obtain ⟨i,z,p,g,ni,iz,jz,_,dp,_,tg,_⟩ := zlabel_gap w hj hn hd jd localLabel label
  have group := an_group w
  obtain ⟨h,gq⟩ := group.reversible.toProbeSum.total g q
  have ho := group.cancel (az_rotate w tg gq lq) (group.reversible.toProbeSum.zero group.origin t).2 am_refl
  obtain ⟨x,mx,_⟩ := am_total w (az_diff_axis w am_unit (am_null w) neg) g
  have gx := ad_right w group neg am_one_left mx am_zero_left
  have xq := an_unique w gx ((ag_rows w am_refl am_refl ho).mp gq)
  exact ⟨d,i,z,p,r,g,q,u,v,hd,jd,ni,iz,jz,jk,kr,dp,am_move w mx am_refl am_refl xq,qa,prod,vb⟩

/-- The first two products are n falling j and (n+2) rising j.
    The last two are j! and (j+1)!. The denominator d is a nonzero count.
    The sign is an ordinary recovered power of the opposite unit. -/
def ZFactorFormula (Q : X → X → Prop) (e o n j a : X) :=
  ∃ k m s x y p r t d u, IntrinsicSum Q j e k ∧ IntrinsicSum Q e m o ∧
    rpow_at Q e o m j s ∧
    ZProduct Q e o (fun i v => IntrinsicSum Q i v n) j x ∧
    ZProduct Q e o (fun i v => ∃ b z, IntrinsicSum Q n e b ∧ IntrinsicSum Q b e z ∧
      IntrinsicSum Q i z v) j y ∧
    ZProduct Q e o (fun i v => IntrinsicSum Q i e v) j p ∧
    ZProduct Q e o (fun i v => IntrinsicSum Q i e v) k r ∧
    am_mul Q e o x y t ∧ am_mul Q e o p r d ∧ rc_count Q e o d ∧ ¬ SameRow Q d o ∧
    am_mul Q e o d a u ∧ am_mul Q e o s t u

theorem zfactor_start (w : rw_marked Q e o f M D P) : ZFactorFormula Q e o n o e := by
  obtain ⟨m,em⟩ := (an_group w).reversible.onto e o
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  refine ⟨e,m,e,e,e,e,e,e,e,e,oe,em,rpow_zero (az_diff_axis w am_unit (am_null w) em),
    zproduct_empty,zproduct_empty,zproduct_empty,?_,am_one_left,am_one_left,count_one w,
    am_one_live w,am_one_left,am_one_left⟩
  exact zproduct_next zproduct_empty (rc_null am_refl) oe (count_one w) oe am_one_left

theorem zfactor_next (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hj : rc_count Q e o j) (hn : rc_count Q e o n) (label : ZLabel Q e o n l)
    (step : ZStep Q e o l j k a b) (le : Within Q e o j n)
    (old : ZFactorFormula Q e o n j a) : ZFactorFormula Q e o n k b := by
  obtain ⟨k',m,s,x,y,p,r,t,D,U,jk',neg,sign,fall,rise,fact,fact',xy,pr,hD,nD,Da,st⟩ := old
  obtain ⟨d,i,z,h,c,g,q,u,v,hd,jd,ni,iz,jz,jk,kc,dh,mg,qa,prod,vb⟩ :=
    zstep_factors w hj hn label step le neg
  have hk := rc_succ hj jk
  have hc := rc_succ hk kc
  have hh := count_add w hj (rc_succ (rc_succ hn ni) iz) jz
  have eq := pin (rw_exact pin (ad_axis w prod)) ((an_group w).single jk' jk)
  subst k'
  obtain ⟨X',dx,_⟩ := am_total w (ad_axis w dh) x
  obtain ⟨Y',hy,_⟩ := am_total w (am_star_axis w (rc_self w hh)) y
  obtain ⟨P',kp,_⟩ := am_total w (ad_axis w prod) p
  obtain ⟨R',cr,_⟩ := am_total w (am_star_axis w (rc_self w hc)) r
  obtain ⟨S',ms,_⟩ := am_total w (ad_axis w mg) s
  obtain ⟨T',gt,_⟩ := am_total w (am_star_axis w (rc_self w (count_mul w hd hh dh))) t
  obtain ⟨D',vD,_⟩ := am_total w (ad_axis w vb) D
  obtain ⟨U',Du,_⟩ := am_total w (ad_axis w Da) u
  have nv := aq_live w prod (roc_live w hj jk) (roc_live w hk kc)
  have right := aq_quad w am_one_left qa am_one_left Da Du
  exact ⟨c,m,S',X',Y',P',R',T',D',U',kc,neg,rpow_succ sign jk ms,
    zproduct_next fall hj jk hd jd dx,zproduct_next rise hj jk hh ⟨i,z,ni,iz,jz⟩ hy,
    zproduct_next fact hj jk hk jk kp,zproduct_next fact' hk kc hc kc cr,
    aq_quad w dh xy dx hy gt,aq_quad w prod pr kp cr vD,
    count_mul w (count_mul w hk hc prod) hD vD,aq_live w vD nv nD,
    am_compose w (aq_comm w vD (ad_axis w Da)) vb Du,aq_quad w mg st ms gt right⟩

/-- Every coefficient through the terminal degree satisfies
    a_j j! (j+1)! = (−1)^j (n falling j) ((n+2) rising j). -/
theorem zcoeff_factors (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (label : ZLabel Q e o n l)
    (path : ZCoeff Q e o l j a) (le : Within Q e o j n) : ZFactorFormula Q e o n j a := by
  refine path (fun j a => Within Q e o j n → ZFactorFormula Q e o n j a)
    (fun _ => zfactor_start w) ?_ le
  intro i k x y hi _ ih step kn
  have bound := ((within_succ_iff w pin hi hn (zstep_succ step)).mp kn).1
  exact zfactor_next w pin hi hn label step bound (ih bound)

#print axioms ZProduct
#print axioms zproduct_empty
#print axioms zproduct_next
#print axioms zstep_factors
#print axioms ZFactorFormula
#print axioms zfactor_start
#print axioms zfactor_next
#print axioms zcoeff_factors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
