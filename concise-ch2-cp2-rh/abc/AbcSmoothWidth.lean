import AbcSmoothExtract
import AbcSmoothDigits
import AbcSmoothPrice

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

variable {A Y U W B H : X}

/-- A fixed prime support and a fixed power ceiling suffice for
    one code relation on all the positive rows below the ceiling. -/
theorem abc_smooth_box (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (rad : AbcRadical Q e o s r)
    (len : CountLength Q e o r j) (hm : rc_count Q e o m) (md : IntrinsicSum Q m e d)
    (dj : rpow_at Q e o d j U) (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (Bd : rpow_at Q e o B d H) (YH : Within Q e o Y H) (UB : am_mul Q e o U B W) :
    AbcSmoothCodes Q e o W (fun x => AbcSmooth Q e o s x ∧ Within Q e o x Y) := by
  have nr := ((abc_radical_iff w hs ns).mp rad).2.1
  have digits := abc_smooth_digits w rad.1 nr (abc_radical_single w hs ns rad) len hm md dj
  obtain ⟨R,all,unique⟩ := abc_smooth_extract w hm md hB nB Bd
    (abc_power_count w (rc_succ hm md) dj) digits UB
  refine ⟨R,?_,unique⟩
  rintro x ⟨⟨hx,nx,support⟩,xY⟩
  refine all x ⟨⟨hx,nx,?_⟩,within_trans w xY YH⟩
  intro p hp px
  exact (rad.2 r rad.1).mp (cd_self w rad.1) p hp.1 hp.2.1
    ((count_image_prime w hp.1 hp.2.1).mp hp) (support p hp px)

/-- For every prescribed exponent, the threshold works for all
    supports s up to Y. All multiplicities are allowed. -/
theorem abc_smooth_width (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ Y s, rc_count Q e o Y → Smaller Q e o T Y → rc_count Q e o s →
        (¬ SameRow Q s o) → Within Q e o s Y →
        ∃ W V, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧
          rpow_at Q e o W k V ∧ Smaller Q e o V Y ∧
          AbcSmoothCodes Q e o W (fun x => AbcSmooth Q e o s x ∧ Within Q e o x Y) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,two⟩ := plus e e
  obtain ⟨m,kk⟩ := plus k k
  obtain ⟨d,md⟩ := plus m e
  have hm := count_add w hk hk kk
  have hd := rc_succ hm md
  have nd := roc_live w hm md
  obtain ⟨D',dm,hD,nD,_⟩ := abc_power w hd nd hm
  obtain ⟨A,hA,_,charge⟩ := abc_distinct_bound w hD
  obtain ⟨T,hT,nT,room⟩ := abc_ceiling_room w two (count_one w) hd hm
    ⟨e,count_one w,am_one_live w,md⟩ A hA
  refine ⟨T,hT,nT,?_⟩
  intro Y s hY TY hs ns sY
  obtain ⟨B,H,Z,V,hB,_,eB,Bd,YH,Bm,_,_,AZ,VY⟩ := room Y hY TY
  have nB := abc_digits_base_live w eB
  obtain ⟨r,rad⟩ := abc_radical_exists w hs ns
  have nr := ((abc_radical_iff w hs ns).mp rad).2.1
  obtain ⟨j,len⟩ := tally_exists w (length_weight w) rad.1 nr
  have hj := tally_output w (length_weight w) len
  obtain ⟨U,dj,hU,nU,_⟩ := abc_power w hd nd hj
  obtain ⟨X',Um,_,_,_⟩ := abc_power w hU nU hm
  obtain ⟨P,Dj,_⟩ := abc_power w hD nD hj
  have DX := rpow_move w Dj am_refl am_refl (am_rev (abc_swap_indices w hj hm dj dm Um Dj))
  obtain ⟨R,_,Ar⟩ := cd_mul w hA rad.1
  obtain ⟨L,_,AY⟩ := cd_mul w hA hY
  have rs := divisor_within w rad.1 ns ((rad.2 s hs).mpr fun _ _ _ _ div => div)
  have XL := within_trans w (charge s r j X' R hs ns rad len DX Ar)
    (abc_mul_mono w hA hY (abc_within_self w A) (within_trans w rs sY) Ar AY)
  obtain ⟨W,hW,UB⟩ := cd_mul w hU hB
  have nW := aq_live w UB nU nB
  obtain ⟨K,Wk,_⟩ := abc_power w hW nW hk
  obtain ⟨a,ha,_,Ta⟩ := TY
  have nY := abc_add_live w hT ha nT Ta
  exact ⟨W,K,hW,nW,Wk,abc_smooth_price w hk kk hU nU hB nB hY nY hA Um Bm AY AZ XL VY UB Wk,
    abc_smooth_box w hs ns rad len hm md dj hB nB Bd YH UB⟩

#print axioms abc_smooth_box
#print axioms abc_smooth_width
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
