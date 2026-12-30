import BOrReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Compare the same two consecutive powers at a retained prime p
    and an omitted prime d. At pass i the latter read i and the
    all-ones triangle through i. The former give
    G(p²) + p = F(p) G(p) + G(d²). -/
theorem bam_column (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : CountPrime Q e o d) (cut : CountDvd Q e o d h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (dd : am_mul Q e o d d l) (pp : am_mul Q e o p p m)
    (pa : BUCoeff Q e o A B h p a) :
    ∀ b r x y z, G d b → G l r → G p x → G m y → am_mul Q e o a x z →
      SameRow Q b i ∧ rc_count Q e o r ∧ BOTotal Q e o (BAOnes Q e) i r ∧
      IntrinsicSum Q a b x ∧ ∃ t, IntrinsicSum Q z r t ∧ IntrinsicSum Q y p t := by
  have src := bu_data w law
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have ra := am_star_axis w (whole_real w (src.2.1 p a hp.1 hp.2.1 pa))
  have rp := cd_axis w hp.1
  have rd := cd_axis w hd.1
  have hl := count_mul w hd.1 hd.1 dd
  have nl := aq_live w dd hd.2.1 hd.2.1
  have hm := count_mul w hp.1 hp.1 pp
  have nm := aq_live w pp hp.2.1 hp.2.1
  refine (path (fun j H => rc_count Q e o j ∧ BOData Q e o H ∧ H e e ∧
    ∀ b r x y z, H d b → H l r → H p x → H m y → am_mul Q e o a x z →
      SameRow Q b j ∧ rc_count Q e o r ∧ BOTotal Q e o (BAOnes Q e) j r ∧
      IntrinsicSum Q a b x ∧ ∃ t, IntrinsicSum Q z r t ∧ IntrinsicSum Q y p t) ?_ ?_).2.2.2
  · intro j jo
    refine ⟨rc_null jo,src,unit,?_⟩
    intro b r x y z db lr px my ax
    have bz := bu_omit w law hd cut (cd_self w hd.1) db
    have rz := bu_omit w law hd cut ⟨d,hd.1,dd⟩ lr
    have eq := src.2.2 p p a x hp.1 hp.2.1 am_refl pa px
    obtain ⟨_,_,pe,prod,add⟩ := be_column_pair w law hp keep pa (count_one w)
      (am_one_right w rp) pp unit px my
    exact ⟨am_trans bz (am_rev jo),rc_null rz,bo_start jo rz,(rc_add_zero w bz).mpr eq,
      z,(rc_add_zero w rz).mpr am_refl,(ag_rows w am_refl
        (am_congr w pe (am_one_right w rp) am_refl am_refl)
        (am_congr w prod ax am_refl am_refl)).mp add⟩
  rintro j k H ⟨hj,data,one,ih⟩ jk
  have hk := rc_succ hj jk
  have start : BODiv Q e o H e e := bo_initial w (cd_self w (count_one w)) one
  refine ⟨hk,bo_repeat_data w data,start,?_⟩
  intro b r x y z db lr px my ax
  obtain ⟨B₀,dB⟩ := data.1 d hd.1 hd.2.1
  obtain ⟨R₀,lR⟩ := data.1 l hl nl
  obtain ⟨X₀,pX⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨Y₀,mY⟩ := data.1 m hm nm
  obtain ⟨Z₀,aX,_⟩ := am_total w ra X₀
  obtain ⟨Bj,hR,tri,AB,t,ZR,Yp⟩ := ih B₀ R₀ X₀ Y₀ Z₀ dB lR pX mY aX
  have Bb := an_swap w (bv_power w data hd (rpow_zero rd) (am_one_right w rd) start dB db)
  have Xx := an_swap w (bv_power w data hp (rpow_zero rp) (am_one_right w rp) start pX px)
  have Rr := an_swap w (bv_power w data hd (rpow_one w rd) dd db lR lr)
  have Yy := an_swap w (bv_power w data hp (rpow_one w rp) pp px mY my)
  have bk := (an_group w).single ((ag_rows w Bj am_refl am_refl).mp Bb) jk
  have ab := az_rotate w AB Bb Xx
  obtain ⟨u,tx⟩ := (an_group w).reversible.toProbeSum.total t x
  obtain ⟨v,read⟩ := bo_exists w (ba_ones w) (rc_null am_refl) hk
  have hb := count_move w hk (am_rev bk)
  exact ⟨bk,count_add w hR hb Rr,bo_next hj tri jk
      (.inl ⟨cd_zero w hk am_refl,b,ba_fold_move w read
        (am_trans (ba_triangle_scan w read) (am_rev bk)),Rr⟩),ab,u,
    bp_grid w ZR ab tx (ag_distrib w Xx aX (am_one_right w ra) ax) Rr,
    bp_swap w Yp tx Yy⟩

#print axioms bam_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
