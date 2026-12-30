import BWScale
import BWCancel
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
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Compare the product and the ordinate square by their remainders.
    This definition uses only the second discriminant. -/
def BWMod (Q : X → X → Prop) (e o p E F T U : X) : Prop :=
  ∃ S N G W, IntrinsicSum Q T E S ∧ BZDelta Q e o F S N ∧
    am_mul Q e o T N G ∧ am_mul Q e o U U W ∧ CongruentCount Q e o p G W

theorem bw_reduce (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (te : IntrinsicSum Q T E S)
    (delta : BZDelta Q e o F S N) (tn : am_mul Q e o T N G) (uu : am_mul Q e o U U W) :
    BWMod Q e o p E F T U ↔ CongruentCount Q e o p G W := by
  refine ⟨?_,fun con => ⟨S,N,G,W,te,delta,tn,uu,con⟩⟩
  rintro ⟨s,r,g,u,ts,⟨_,_,_,sq,ff,ii,lr⟩,tr,us,con⟩
  obtain ⟨_,_,_,SS,FF,II,LN⟩ := delta
  have grp := an_group w
  have sS := grp.single ts te
  have iI := grp.single ff FF
  have lL := grp.single ((ag_rows w iI iI am_refl).mp ii) II
  have rN := grp.cancel ((ag_rows w lL am_refl am_refl).mp lr) LN (am_congr w sq SS sS sS)
  obtain ⟨hg,hu⟩ := residue_counts w hp con
  have left := residue_of_row w hp np hg (am_congr w tr tn am_refl rN)
  have right := residue_of_row w hp np hu (am_congr w us uu am_refl am_refl)
  exact residue_trans w hp (residue_symm left) (residue_trans w hp con right)

/-- It suffices to cancel the common scale of the two output
    rows. The arithmetic may use a different modulus on each side. -/
theorem bw_transfer (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (kk : am_mul Q e o k k l) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (cancel : ∀ r s u v, rc_count Q e o r → rc_count Q e o s →
      am_mul Q e o l r u → am_mul Q e o l s v →
      (CongruentCount Q e o a u v ↔ CongruentCount Q e o p r s))
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xr : IntrinsicSum Q x d R) (jr : am_mul Q e o j R T) (ky : am_mul Q e o k y U) :
    BWMod Q e o a E F T U ↔ BQPoint Q e o p c x y := by
  obtain ⟨_,dd,dc⟩ := id cube
  have hc := count_mul w hd (count_mul w hd hd dd) dc
  have hn := rc_succ (count_one w) two
  have hk := count_mul w (count_mul w hn hn nn) hn jn
  obtain ⟨i,hi,xx⟩ := cd_mul w hx hx
  obtain ⟨Z,hZ,xa⟩ := cd_mul w hx hi
  obtain ⟨B,zc⟩ := (an_group w).reversible.toProbeSum.total Z c
  have hb := count_add w hZ hc zc
  obtain ⟨v,hv,yy⟩ := cd_mul w hy hy
  have hl := count_mul w hk hk kk
  obtain ⟨G,_,lb⟩ := cd_mul w hl hb
  obtain ⟨W,_,lv⟩ := cd_mul w hl hv
  have xc : hs_cube Q e o x Z := ⟨i,xx,xa⟩
  obtain ⟨S,N,te,delta,tn⟩ := bw_measure w two en nn jn cube qd Ad aa he jf xr jr xc zc kk lb
  have test := (bw_reduce w ha na te delta tn (aq_quad w kk yy ky ky lv)).trans
    (cancel B v G W hb hv lb lv)
  obtain ⟨_,_,first⟩ := residue_exists w hb hp np
  obtain ⟨_,_,second⟩ := residue_exists w hv hp np
  have read := bq_reduce w hp xc zc yy first second
  refine test.trans ⟨fun con => ⟨Z,B,v,xc,zc,yy,con⟩,?_⟩
  intro hit
  exact ⟨_,_,_,residue_move w first (read.mp hit),second⟩

#print axioms BWMod
#print axioms bw_reduce
#print axioms bw_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
