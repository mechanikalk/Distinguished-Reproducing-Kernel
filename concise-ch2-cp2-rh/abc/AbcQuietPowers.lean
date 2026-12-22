import AbcQuietCodes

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

variable {B H R C U V W E : X}

/-- For g=mk, n=m(k+1), h=2n and H=B^h, the same support cutoff
    s=B^g gives the exact equality (s²)^(k+1)=H^k. -/
theorem abc_quiet_powers (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (hm : rc_count Q e o m) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (mk : am_mul Q e o m k g) (ml : am_mul Q e o m l n) (nn : IntrinsicSum Q n n h)
    (Bg : rpow_at Q e o B g s) (Bh : rpow_at Q e o B h H) :
    ∃ z u, am_mul Q e o s s z ∧ rpow_at Q e o z l u ∧ rpow_at Q e o H k u := by
  obtain ⟨R,Bm,hR,nR,_⟩ := abc_power w hB nB hm
  obtain ⟨x,Rx,_⟩ := abc_power w hR nR hk
  have Rk := rpow_move w Rx am_refl am_refl (rpow_unique w (abc_power_iterate w Bm Rx mk) Bg)
  obtain ⟨y,Rl,_⟩ := abc_power w hR nR hl
  have Bn := abc_power_iterate w Bm Rl ml
  have yy := (rpow_add_iff w Bn Bn nn).mp Bh
  have hs := abc_power_count w hB Bg
  obtain ⟨z,hz,ss⟩ := cd_mul w hs hs
  obtain ⟨d,_,RR⟩ := cd_mul w hR hR
  have dk := (rpow_product w RR Rk Rk).mpr ss
  have dl := (rpow_product w RR Rl Rl).mpr yy
  have ns := abc_power_live w hB nB Bg
  obtain ⟨u,zl,_⟩ := abc_power w hz (aq_live w ss ns ns) hl
  obtain ⟨v,Hk,_⟩ := abc_power w (abc_power_count w hB Bh) (abc_power_live w hB nB Bh) hk
  exact ⟨z,u,ss,zl,rpow_move w Hk am_refl am_refl (abc_swap_indices w hl hk dl dk Hk zl)⟩

/-- At the same ceiling H, one width B works for every admissible
    support. The previous width theorem may choose a different
    relation and width for each support. -/
theorem abc_quiet_width (w : rw_marked Q e o f M D P) (hh : rc_count Q e o h) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ B H, rc_count Q e o B → rpow_at Q e o B h H → Smaller Q e o T H →
      ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a H →
        AbcSmoothCodes Q e o B (fun x => AbcSmooth Q e o a x ∧ Within Q e o x H) := by
  obtain ⟨T,hT,nT,all⟩ := abc_smooth_width w hh
  refine ⟨T,hT,nT,?_⟩
  intro B H hB Bh TH a ha na aH
  obtain ⟨U,v,hU,_,Uh,vH,codes⟩ := all H a (abc_power_count w hB Bh) TH ha na aH
  refine abc_quiet_widen w hB ((abc_order w hU hB).resolve_right ?_) codes
  rintro ⟨i,hi,_,Bi⟩
  exact read_no_back w vH (abc_power_mono w hB hU ⟨i,hi,Bi⟩ Bh Uh)

/-- The two alternatives cost 2 B² s codes in total. Since B>2,
    this leaves space below B^(g+3) for one further row. -/
theorem abc_quiet_cost (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e E) (hB : rc_count Q e o B) (EB : Smaller Q e o E B)
    (Bg : rpow_at Q e o B g s) (gE : IntrinsicSum Q g E i) (ia : IntrinsicSum Q i e a)
    (Ba : rpow_at Q e o B a V) :
    ∃ C W U, am_mul Q e o B B C ∧ IntrinsicSum Q C C W ∧ am_mul Q e o W s U ∧
      rc_count Q e o U ∧ (¬ SameRow Q U o) ∧ Smaller Q e o U V := by
  have hE := rc_succ (count_one w) two
  have nE := roc_live w (count_one w) two
  have nB := abc_digits_base_live w (abc_slot_split w hB (count_one w) (count_one w) two EB).1
  have hs := abc_power_count w hB Bg
  obtain ⟨C,hC,BB⟩ := cd_mul w hB hB
  obtain ⟨W,_,EC⟩ := cd_mul w hE hC
  obtain ⟨R,hR,Cs⟩ := cd_mul w hC hs
  obtain ⟨U,hU,ER⟩ := cd_mul w hE hR
  have nR := aq_live w Cs (aq_live w BB nB nB) (abc_power_live w hB nB Bg)
  have BE := rpow_succ (rpow_one w (cd_axis w hB)) two BB
  have Bi := rpow_add w BE Bg (an_swap w gE) Cs
  have BR := (rpow_step w Bi ia).mp Ba
  exact ⟨C,W,U,BB,(ri_double w two).mp EC,am_compose w EC Cs ER,hU,aq_live w ER nE nR,
    (abc_dilate w hE hB hR nR (aq_comm w ER (cd_axis w hR))
      (aq_comm w BR (cd_axis w hR))).mp EB⟩

#print axioms abc_quiet_powers
#print axioms abc_quiet_width
#print axioms abc_quiet_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
