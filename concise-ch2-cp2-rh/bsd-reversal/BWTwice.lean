import BWMeasure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d j k n q x y A E F G H J N R S T U : X}

/-- Once the shifted row, discriminant and product have been measured,
    the only remaining equation compares the ordinate square to that product. -/
theorem bw_dual (w : rw_marked Q e o f M D P)
    (te : IntrinsicSum Q T E S) (delta : BZDelta Q e o F S N)
    (tn : am_mul Q e o T N G) :
    BZDual Q e o E F T U ↔ ZRational Q e o T ∧ ZRational Q e o U ∧ am_mul Q e o U U G := by
  refine ⟨?_,fun h => ⟨h.1,h.2.1,S,N,G,te,delta,tn,h.2.2⟩⟩
  rintro ⟨hT,hU,s,r,g,ts,⟨z,i,l,sq,ff,ii,lr⟩,tr,uu⟩
  obtain ⟨Z,I,L,SS,FF,II,LN⟩ := delta
  have grp := an_group w
  have sS := grp.single ts te
  have iI := grp.single ff FF
  have lL := grp.single ((ag_rows w iI iI am_refl).mp ii) II
  have rN := grp.cancel ((ag_rows w lL am_refl am_refl).mp lr) LN (am_congr w sq SS sS sS)
  exact ⟨hT,hU,am_move w uu am_refl am_refl (am_congr w tr tn am_refl rN)⟩

/-- The second companion at (4(x+d),8y) recovers the original point
    test. The two live scale factors recover rationality in reverse. -/
theorem bw_twice (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : ZRational Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (xr : IntrinsicSum Q x d R) (jr : am_mul Q e o j R T) (ky : am_mul Q e o k y U) :
    BZDual Q e o E F T U ↔ BJPoint Q e o c x y := by
  have hn := zr_whole w (.inl (rc_succ (count_one w) two))
  have hj := zr_mul w hn hn nn
  have hk := zr_mul w hj hn jn
  have live := ri_two_live w two
  have nj := aq_live w nn live live
  have nk := aq_live w jn nj live
  have test : ZRational Q e o x → ZRational Q e o y →
      (BZDual Q e o E F T U ↔ FibrePoint Q e o c x y) := by
    intro hx hy
    obtain ⟨Z,xc,_⟩ := denominator_cube w (zr_axis w hx)
    obtain ⟨B,zc⟩ := (an_group w).reversible.toProbeSum.total Z c
    obtain ⟨L,kk,_⟩ := am_total w (zr_axis w hk) k
    have al := am_closed w kk (zr_axis w hk)
    obtain ⟨G,lb,_⟩ := am_total w al B
    obtain ⟨S,N,te,delta,tn⟩ := bw_measure w two en nn jn cube qd Ad aa he jf xr jr xc zc kk lb
    have read := bw_dual (U:=U) w te delta tn
    have point := bsd_pullback (v:=y) w xc zc
    constructor
    · intro dual
      obtain ⟨v,yy,_⟩ := am_total w (zr_axis w hy) y
      obtain ⟨_,lv,_⟩ := am_total w al v
      have eq := am_congr w (aq_quad w kk yy ky ky lv) (read.mp dual).2.2 am_refl am_refl
      have vb := (am_cancel w (aq_live w kk nk nk) lv lb).mpr eq
      exact point.mpr (am_move w yy am_refl am_refl vb)
    intro pt
    exact read.mpr ⟨zr_mul w hj (zr_add w hx hd xr) jr,zr_mul w hk hy ky,
      aq_quad w kk (point.mp pt) ky ky lb⟩
  constructor
  · intro dual
    have hx := zr_sub w (bp_div w hj dual.1 nj jr) hd (an_swap w xr)
    have hy := bp_div w hk dual.2.1 nk ky
    exact ⟨hx,hy,(test hx hy).mp dual⟩
  exact fun pt => (test pt.1 pt.2.1).mpr pt.2.2

#print axioms bw_dual
#print axioms bw_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
