import BYwLift3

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Increase the prescribed allowance before taking a witness on
    the earlier layer. The next layer beats the requested allowance
    either at that exponent or at its immediate successor. -/
theorem byw_lift_step (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (two : IntrinsicSum Q e e b) (hb : CountPrime Q e o b) (cut : CountDvd Q e o b h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (prev : BYwRed Q e o b p G) : BYwRed Q e o b p (BODiv Q e o G) := by
  intro c hc
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,hm,_,bound⟩ := byw_lift_omit w hA hB mask two hb cut (bo_more path ij)
  obtain ⟨q,pp⟩ := plus p p
  obtain ⟨k,hk,qc⟩ := cd_mul w (count_add w hp.1 hp.1 pp) hc
  obtain ⟨l,hl,cb⟩ := cd_mul w hc hb.1
  obtain ⟨d,hd,mb⟩ := cd_mul w hm hb.1
  obtain ⟨g,kl⟩ := plus k l
  have hg := count_add w hk hl kl
  obtain ⟨s,gd⟩ := plus g d
  have hs := count_add w hg hd gd
  obtain ⟨n,a,v,y,z,u,pa,bv,ay,sv,yz,neg⟩ := prev s hs
  have hv := bmo_count w hb.1 bv
  have hz := count_mul w hs hv sv
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  rcases rpow_cases pa with ⟨_,ae⟩|⟨i',a',pa',step,pd⟩
  · have ey := data.2.2 e a e y (count_one w) (am_one_live w) (am_rev ae)
      (bk_unit w (bu_start am_refl am_refl) path) ay
    exact (blj_conflict w (count_add w (count_move w (count_one w) ey) hz yz) neg).elim
  obtain ⟨t,ht,at'⟩ := cd_mul w hp.1 (bmo_count w hp.1 pa)
  obtain ⟨V',hV,bV⟩ := cd_mul w hb.1 hv
  obtain ⟨n',nn⟩ := plus n e
  have pt := rpow_succ pa nn at'
  have bN := rpow_succ bv nn bV
  obtain ⟨x,y',r,h',α,β,γ,ax,ty,Vr,hh,hq,py,hx,ar,by'⟩ :=
    byw_lift_pair w hA hB mask hp keep hb cut path ij pp pa' step bv pd at' bV ay
  obtain ⟨X',hX,cv⟩ := cd_mul w hc hv
  obtain ⟨Y',hY,cV⟩ := cd_mul w hc hV
  obtain ⟨T',_,mV⟩ := cd_mul w hm hV
  obtain ⟨A',xX⟩ := plus x X'
  obtain ⟨B',yY⟩ := plus y' Y'
  have out := bo_repeat_data w data
  have wx := out.2.1 a x (bmo_count w hp.1 pa) (bmo_live w hp.2.1 pa) ax
  have wy := out.2.1 t y' ht (bmo_live w hp.2.1 pt) ty
  rcases bul_sign w (whole_add w wx (.inl hX) xX) with hA'|hit
  case inr => exact ⟨n,a,v,x,X',A',pa,bv,ax,cv,xX,hit⟩
  rcases bul_sign w (whole_add w wy (.inl hY) yY) with hB'|hit
  case inr => exact ⟨n',t,V',y',Y',B',pt,bN,ty,cV,yY,hit⟩
  obtain ⟨_,_,_,hi,aj,br,gz⟩ := byw_lift_charge w hh hq hg hv hX qc cb mb kl gd bV cv cV
    mV (bound n' V' r T' bN Vr mV) sv
  exact (byw_lift_force w hp hh hz yz neg py hx ar by' hi aj br gz xX yY hA' hB').elim

/-- The same retained prime works through all the divisor layers. -/
theorem byw_lift (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (two : IntrinsicSum Q e e b) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (base : BYwRed Q e o b p (BUCoeff Q e o A B h)) : BYwRed Q e o b p G := by
  obtain ⟨_,⟨r,ee,hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have rb := (an_group w).single ee two
  have hb : CountPrime Q e o b := ⟨rc_succ (count_one w) two,ri_two_live w two,
    fun be => hr.2.2.1 (am_trans rb be),
    fun _ _ hu hv uv => hr.2.2.2 _ _ hu hv (am_move w uv am_refl am_refl (am_rev rb))⟩
  refine (path (fun j H => BORepeat Q e o (BUCoeff Q e o A B h) j H ∧ BYwRed Q e o b p H)
    (fun _ jo => ⟨bo_begin jo,base⟩) ?_).2
  rintro _ _ _ ⟨old,prev⟩ ij
  exact ⟨bo_more old ij,byw_lift_step w hA hB mask hp keep two hb
    (cd_move w cut rb am_refl) old ij prev⟩

/-- The mask contains both two and three. A prime exceeds one,
    and four is a product of two nonunits. -/
theorem byw_gt_four (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (two : IntrinsicSum Q e e b) (four : am_mul Q e o b b q) : Smaller Q e o q p := by
  obtain ⟨n,t,j,k,c,d,g,y,u,l,r,ee,et,nn,cubeT,cubeA,bb,jc,kd,gy,uu,tl,nr⟩ := mask
  have one := count_one w
  have hn := rc_succ one ee
  have ht := count_add w one hn et
  have hj := count_mul w hn hn nn
  have hg := whole_mul w (.inl hj) (bp_whole_cube w hA cubeA) jc
  have hy := whole_mul w (bp_whole_cube w (.inl ht) cubeT) (.inl (whole_square w hB bb)) kd
  have hl := whole_square w (whole_add w hg hy gy) uu
  have hr := count_mul w ht hl tl
  have th := cd_trans w (show CountDvd Q e o t r from ⟨l,hl,tl⟩)
    ⟨n,hn,aq_comm w nr (cd_axis w hr)⟩
  have step : ∀ x, Within Q e o x p → ¬ SameRow Q x p → Smaller Q e o x p := by
    rintro x ⟨i,hi,xi⟩ miss
    exact ⟨i,hi,fun io => miss ((rc_add_zero w io).mp xi),xi⟩
  have ep := step e (be_pos w hp.1 hp.2.1) (fun ep => hp.2.2.1 (am_rev ep))
  have np := step n (bcv_less w ep ee) (fun np => keep ⟨r,hr,am_move w nr np am_refl am_refl⟩)
  have tp := step t (bcv_less w np (an_swap w et))
    (fun tp => keep (cd_move w th tp am_refl))
  have bn := (an_group w).single two ee
  have nq := am_move w four bn bn am_refl
  have tq := defect_assoc w (an_swap w et) ee ((ri_double w ee).mp nq)
  refine step q (bcv_less w tp tq) ?_
  intro qp
  have ne : ¬ SameRow Q n e := fun ne => am_one_live w
    (rc_injective w ee (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1) ne)
  exact ne ((hp.2.2.2 n n hn hn (am_move w nq am_refl am_refl qp)).resolve_left ne)

#print axioms byw_lift_step
#print axioms byw_lift
#print axioms byw_gt_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
