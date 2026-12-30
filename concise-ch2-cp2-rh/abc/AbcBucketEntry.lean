import AbcBucketRadical
import AbcBucketWidth
import AbcCeilingMass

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

variable {A B E F H N T R V W Y U : X}

/-- Choose the radical ceiling after reading the leading position of
    the label. Both the position and the two-column code fit at this base. -/
theorem abc_bucket_entry (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (hq : rc_count Q e o q)
    (hN : rc_count Q e o N) (ht : rc_count Q e o t)
    (two : IntrinsicSum Q e e A) (three : IntrinsicSum Q A e T)
    (Tk : am_mul Q e o T k F) (nf : IntrinsicSum Q N A F)
    (ql : am_mul Q e o q l h) (Tt : am_mul Q e o T t h)
    (tt : IntrinsicSum Q t t r) (rt : IntrinsicSum Q r t h)
    (Ve : IntrinsicSum Q V e h) (We : IntrinsicSum Q W e V)
    (xt : Within Q e o x t) (nx : am_mul Q e o N x s)
    (se : IntrinsicSum Q s E t) (over : AbcBucketOverhead Q e l q F E)
    (hB : rc_count Q e o B) (AB : Smaller Q e o A B) (hBt : Smaller Q e o h B)
    (bh : rpow_at Q e o B h H) (bw : rpow_at Q e o B W U)
    (bF : rpow_at Q e o B F R) (eR : Smaller Q e o e R)
    (rx : rpow_at Q e o R x v) (yH : Within Q e o Y H)
    (hY : rc_count Q e o Y) (mass : AbcCeilingMass Q e o k Y a b j) (jv : Within Q e o j v) :
    rc_count Q e o j ∧ ∃ c z i d L C p, rc_count Q e o z ∧ Smaller Q e o z B ∧
      IntrinsicSum Q z e i ∧ rpow_at Q e o R i L ∧ rc_count Q e o p ∧
      Smaller Q e o p C ∧ AbcLabel Q e o B l A a b c p ∧ Smaller Q e o j L ∧
      rc_count Q e o C ∧ am_mul Q e o L C d ∧ Within Q e o d U := by
  obtain ⟨hj,nj,c,n,g,Ck,Gk,O,point,cy,ck,gk,jg,lt⟩ := mass
  have hR := abc_power_count w hB bF
  obtain ⟨z,digits⟩ := abc_digits_exists w hR eR hj nj
  obtain ⟨hz,J,L,rz,rJ,Jj,jL⟩ := abc_digits_range w hR eR digits
  have zx := (abc_index_order w hR eR rz rx).mpr (within_trans w Jj jv)
  obtain ⟨p,hp,zp⟩ := within_trans w zx xt
  have tB := (abc_slot_split w hB (count_add w ht ht tt) ht rt hBt).2
  have zB := (abc_slot_split w hB hz hp zp tB).1
  obtain ⟨i,zi⟩ := (an_group w).reversible.toProbeSum.total z e
  have ri := rpow_succ rz zi rJ
  have hT := rc_succ (rc_succ (count_one w) two) three
  obtain ⟨D',hD,Fi⟩ := cd_mul w (count_mul w hT hk Tk) (rc_succ hz zi)
  obtain ⟨_,u,d,K,raw,_,hu,hd,hK⟩ := abc_span w hl hp hq
  have span : AbcSpan Q e o l p q h u d K := ⟨ql,raw.2⟩
  obtain ⟨G,DK⟩ := (an_group w).reversible.toProbeSum.total D' K
  have GW := abc_bucket_width w hN two nf zp zx nx se over span tt rt Ve We zi Fi DK
  have WB := (abc_slot_split w hB (rpow_count bw) (count_one w) We
    (abc_slot_split w hB (rc_succ (rpow_count bw) We) (count_one w) Ve hBt).1).1
  have hG := count_add w hD hK DK
  have GB := (abc_order w hB hG).resolve_left (fun BG => read_no_back w WB (within_trans w BG GW))
  have KB := (abc_slot_split w hB hD hK DK GB).2
  obtain ⟨_,_,_,_,_,pp,ap,_,_,ll,ii,dy,yk⟩ := span.2
  have hi := count_add w hl hl ll
  have hy := count_add w hi hi ii
  have yB := (abc_slot_split w hB (count_add w hd hy dy) (count_one w) yk KB).1
  have dB := (abc_slot_split w hB hd hy dy yB).1
  have Tp : am_mul Q e o T p u := by
    obtain ⟨a',_,mul⟩ := cd_mul w hT hp
    have au := (an_group w).single (ad_right w (an_group w) three
      ((ri_double w two).mpr pp) am_one_left mul) ap
    exact am_move w mul am_refl am_refl au
  have eB := (abc_slot_split w hB (count_one w) (count_one w) two AB).1
  have nB := abc_digits_base_live w eB
  obtain ⟨P',bu,_⟩ := abc_power w hB nB hu
  obtain ⟨C,bK,hC,_⟩ := abc_power w hB nB hK
  obtain ⟨_,_,_,_,hg,ng,_⟩ := abc_positive w point
  have cH := within_trans w cy yH
  have gP := abc_bucket_radical w hB eB hg ng hY hj hk nk hT hz hp Tk Tt Tp zp
    bF rz bh bu Jj gk ck jg lt yH
  obtain ⟨code,hcode,codeC,label⟩ := abc_label_bound w point hl nl hp hq span two hB AB dB
    bh bu bK cH gP
  have bL := abc_power_iterate w bF ri Fi
  obtain ⟨out,_,LC⟩ := cd_mul w (abc_power_count w hB bL) hC
  exact ⟨hj,c,z,i,out,L,C,code,hz,zB,zi,ri,hcode,codeC,label,jL,hC,LC,
    (abc_index_order w hB eB (rpow_add w bL bK DK LC) bw).mp GW⟩

#print axioms abc_bucket_entry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
