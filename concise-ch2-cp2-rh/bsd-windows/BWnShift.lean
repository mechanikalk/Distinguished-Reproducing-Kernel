import BWnShiftIterate
import BWnShiftPrice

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
variable {F G R : X → X → Prop} {A B h g : X}

/-- A single finite support transfers the requested scale to every
    positive index in the same residue class. The rarity scale may
    be taken as large as required for the linear constant. -/
theorem bwn_shift_rare (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (linear : BGrLinear Q e o c G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hk : rc_count Q e o k) :
    ∃ t R, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BCvRare Q e o R k ∧
      ∀ n u q x y, rc_count Q e o n → ¬ SameRow Q n o → R n u → SameRow Q u o →
        rc_count Q e o q → ¬ SameRow Q q o →
        (∀ p, CountPrime Q e o p → CountDvd Q e o p n → CountDvd Q e o p t →
          CountDvd Q e o p q) → G q x → am_mul Q e o m x y → Box Q e o y q := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  have fac := bsp_factor w hA hB hh path
  obtain ⟨d,s,hd,nd,ds,base,hb,nb,save⟩ := bwn_shift_saving w hA hB mask nh path
  obtain ⟨g,hg,dc⟩ := cd_mul w hd hc
  obtain ⟨j,_,gm⟩ := cd_mul w hg hm
  have dg := be_mono w hd (be_pos w hc nc) (am_one_right w (cd_axis w hd)) dc
  have gj := be_mono w hg (be_pos w hm nm) (am_one_right w (cd_axis w hg)) gm
  obtain ⟨l,hl,dl⟩ := within_trans w dg gj
  obtain ⟨t,R,ht,nt,_,rare,all⟩ :=
    bwn_shift_iterate w data fac hc linear dc hd nd ds hb nb save hl j k dl hk
  refine ⟨t,R,ht,nt,rare,?_⟩
  intro n u q x y hn nn nu uo hq nq same qx mx
  obtain ⟨r,_,gq⟩ := cd_mul w hg hq
  obtain ⟨z,gy,_⟩ := am_total w (cd_axis w hg) y
  exact be_drop w hg (aq_live w dc nd nc) hq
    (whole_mul w (.inl hm) (data.2.1 q x hq nq qx) mx) gy gq
    (all n u q x z r hn nn nu uo hq nq same qx (am_compose w gm mx gy) gq)

/-- Reduce the start z modulo the single support selected before z.
    The parallel scan ends by 2l. Its charge pays one copy of l n,
    and the ordinary terms cost at most another copy. -/
theorem bwn_shift (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BWnShift Q e o G := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  obtain ⟨c,hc,nc,linear⟩ := bcv_linear w hA hB mask nh path
  have plus := (an_group w).reversible.toProbeSum.total
  intro m hm nm
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨u,hu,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  obtain ⟨k,hk,uc⟩ := cd_mul w hu hc
  obtain ⟨d,kd⟩ := plus k k
  obtain ⟨t,R,ht,nt,⟨out,pos,b,hb,rare⟩,save⟩ :=
    bwn_shift_rare w hA hB mask nh path hc nc linear hu (aq_live w pm (ri_two_live w two) nm)
      (count_add w hk hk kd)
  obtain ⟨v,hv,after⟩ := bb_middle_after w hb ht
  refine ⟨v,hv,?_⟩
  intro z l n j i a B' V x y hz hl vl zl hj jl zj left right aV mV ln
  obtain ⟨bl,tl,_⟩ := after l vl
  have hn := count_add w hz hl zl
  have in' := bds_harmonic_add w (bo_inside w) jl zj zl
  obtain ⟨q,r,hq,hr,⟨d',hd',_,rd⟩,H,tq,Hr⟩ := residue_exists w hz ht nt
  have rl := within_trans w ⟨d',hd',rd⟩ tl
  obtain ⟨I,rj⟩ := plus r j
  have hI := count_add w hr hj rj
  obtain ⟨C,cnt⟩ := bo_exists w out (rc_null am_refl) hI
  obtain ⟨K,kC,_⟩ := am_total w (cd_axis w hk) C
  have Kl := bwn_shift_price w out pos hk kd rare hl bl hI rl jl rj cnt kC
  obtain ⟨s,hs,kn⟩ := cd_mul w hk hn
  obtain ⟨J,_,nj⟩ := cd_mul w hn hj
  obtain ⟨S,sC,_⟩ := am_total w (cd_axis w hs) C
  obtain ⟨L,JS⟩ := plus J S
  obtain ⟨X',uV,_⟩ := am_total w (cd_axis w hu) V
  have box : Box Q e o X' L := by
    refine bwn_shift_scan w data out pos hu hn hs hz hr Hr ?_ left hj zj rj in' right cnt
      aV uV nj sC JS
    intro b p a u' x y d hb nb bn hp np Hp hit chg ua sy ny
    refine bwn_shift_term w linear hc hu hn uc kn hb nb bn hit (pos p u' hp np chg)
      ua sy ny ?_
    intro uo
    exact save p u' b a x hp np chg uo hb nb
      (fun _ _ pp pt => cd_add w (cd_trans w pt ⟨q,hq,tq⟩) pp Hp) hit ua
  have nl := aq_comm w ln (cd_axis w hn)
  have nK := bhc_assoc w (aq_comm w kn (cd_axis w hn)) kC sC
  have whole := bpo_diff w (bo_signed w data right) (bo_signed w data left) (an_swap w aV)
  refine bb_middle_half w two hm pm whole (count_mul w hl hn ln) mV uV ?_
  intro Y yy
  exact be_extent w (bds_harmonic_add w (be_mono w hn jl nj nl)
    (be_mono w hn Kl nK nl) JS yy) box

#print axioms bwn_shift_rare
#print axioms bwn_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
