import BHqReturn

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

/-- At a step from a to d the square gains exactly a+d. From b
    onwards the new prefix supplies at least l times this gain.
    Before b the fixed allowance l b² covers the entire square. -/
theorem bpg_lift_square (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (pos : ∀ d x, rc_count Q e o d → ¬ SameRow Q d o → F d x → rc_count Q e o x)
    (hl : rc_count Q e o l) (ll : IntrinsicSum Q l l m) (hb : rc_count Q e o b)
    (large : ∀ n x y, rc_count Q e o n → Within Q e o b n →
      BOScan Q e o F o n x → am_mul Q e o m n y → Within Q e o y x)
    (bb : am_mul Q e o b b p) (lp : am_mul Q e o l p t)
    (total : BOTotal Q e o F n x) :
    rc_count Q e o x ∧ ∀ u v y, am_mul Q e o n n u → am_mul Q e o l u v →
      IntrinsicSum Q x t y → Within Q e o v y := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ht := count_mul w hl (count_mul w hb hb bb) lp
  refine total (fun i z => rc_count Q e o z ∧ ∀ u v y, am_mul Q e o i i u →
    am_mul Q e o l u v → IntrinsicSum Q z t y → Within Q e o v y) ?_ ?_
  · intro i z io zo
    refine ⟨rc_null zo,?_⟩
    intro u v y ii lu zt
    have vo := (am_zero w lu).mpr (.inr ((am_zero w ii).mpr (.inl io)))
    exact ⟨y,count_add w (rc_null zo) ht zt,an_swap w ((rc_add_zero w vo).mpr am_refl)⟩
  intro a d j z ha ih ae step
  have hd := rc_succ ha ae
  obtain ⟨_,g,scan,jg⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  have hz := count_add w ih.1 (bsz_flat_mono w src pos hd hd (bo_inside w) scan scan).1 jg
  refine ⟨hz,?_⟩
  intro u v y dd lu zt
  obtain ⟨r,hr,db|bd⟩ := rc_distance w hd hb
  · have up := be_both w hd hb ⟨r,hr,db⟩ dd bb
    exact within_trans w (be_mono w hl up lu lp) ⟨z,hz,an_swap w zt⟩
  obtain ⟨s,hs,aa⟩ := cd_mul w ha ha
  obtain ⟨i,_,ls⟩ := cd_mul w hl hs
  obtain ⟨q,jt⟩ := plus j t
  obtain ⟨c,ad⟩ := plus a d
  obtain ⟨h,_,lc⟩ := cd_mul w hl (count_add w ha hd ad)
  obtain ⟨k,_,ld⟩ := cd_mul w hl hd
  obtain ⟨m₁,_,md⟩ := cd_mul w (count_add w hl hl ll) hd
  obtain ⟨a₁,_,la⟩ := cd_mul w hl ha
  have ak := be_mono w hl ⟨e,count_one w,ae⟩ la ld
  have hm := bds_harmonic_add w ak (bo_inside w) (ag_distrib w ad la ld lc)
    (ad_right w grp ll ld ld md)
  have hg := within_trans w hm (large d g m₁ hd ⟨r,hr,bd⟩ scan md)
  exact bds_harmonic_add w (ih.2 s i q aa ls jt) hg
    (ag_distrib w (bp_square_gap w aa dd ad ae am_one_left) ls lc lu) (bp_swap w jg zt jt)

/-- A prefix eventually above every linear multiple forces the
    second scan above every square multiple. Doubling the cutoff
    absorbs the allowance carried by the early prefixes. -/
theorem bpg_lift (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (pos : ∀ d x, rc_count Q e o d → ¬ SameRow Q d o → F d x → rc_count Q e o x)
    (large : ∀ m, rc_count Q e o m → ∃ b, rc_count Q e o b ∧
      ∀ n x y, rc_count Q e o n → Within Q e o b n →
        BOScan Q e o F o n x → am_mul Q e o m n y → Within Q e o y x)
    (hk : rc_count Q e o k) :
    ∃ c, rc_count Q e o c ∧ ∀ n x u v, rc_count Q e o n → Within Q e o c n →
      BOTotal Q e o F n x → am_mul Q e o n n u → am_mul Q e o k u v → Within Q e o v x := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨l,kk⟩ := plus k k
  have hl := count_add w hk hk kk
  obtain ⟨m,ll⟩ := plus l l
  obtain ⟨b,hb,bound⟩ := large m (count_add w hl hl ll)
  obtain ⟨c,dbl⟩ := plus b b
  have hc := count_add w hb hb dbl
  obtain ⟨p,hp,bb⟩ := cd_mul w hb hb
  obtain ⟨t,_,lp⟩ := cd_mul w hl hp
  obtain ⟨q,hq,bc⟩ := cd_mul w hb hc
  obtain ⟨i,_,kp⟩ := cd_mul w hk hp
  obtain ⟨j,_,kq⟩ := cd_mul w hk hq
  have jt := grp.single (ag_distrib w (ag_distrib w dbl bb bb bc) kp kp kq)
    (ad_right w grp kk kp kp lp)
  refine ⟨c,hc,?_⟩
  intro n x u v hn cn total nn ku
  obtain ⟨r,_,bn⟩ := cd_mul w hb hn
  have low := within_trans w (be_mono w hb cn bc bn)
    (be_mono w hn (within_trans w ⟨b,hb,dbl⟩ cn) (aq_comm w bn (cd_axis w hn)) nn)
  have tv := be_mono w hk low (am_move w kq am_refl am_refl jt) ku
  obtain ⟨s,_,lu⟩ := cd_mul w hl (count_mul w hn hn nn)
  obtain ⟨y,xt⟩ := plus x t
  obtain ⟨z,xv⟩ := plus x v
  have sy := (bpg_lift_square w src pos hl ll hb bound bb lp total).2 u s y nn lu xt
  exact be_skip w (ad_right w grp kk ku ku lu) xv
    (within_trans w sy (bds_harmonic_add w (bo_inside w) tv xt xv))

#print axioms bpg_lift_square
#print axioms bpg_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
