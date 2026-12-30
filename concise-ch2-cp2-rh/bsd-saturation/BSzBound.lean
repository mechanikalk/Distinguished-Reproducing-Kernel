import BSzDiv
import BSzStop

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P W G : X → X → Prop}
variable {e o f i j s : X}

/-- At equal depth, restoring the last summand at each pass can only
    increase the number of chains. -/
theorem bsz_bound_cover (w : rw_marked Q e o f M D P)
    (path : BInStack Q e o (BAOnes Q e) s W) :
    ∃ G, BORepeat Q e o (BAOnes Q e) s G ∧
      ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o → W n x → G n y → Within Q e o x y := by
  refine (path (fun r H => BOData Q e o H ∧ ∃ G, BORepeat Q e o (BAOnes Q e) r G ∧
    ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o → H n x → G n y →
      Within Q e o x y) ?_ ?_).2
  · intro r ro
    refine ⟨ba_ones w,_,bo_begin ro,?_⟩
    intro n x y _ _ xe ye
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans xe (am_rev ye))⟩
  rintro a b H ⟨src,F,prev,le⟩ ab
  refine ⟨bin_data w src,_,bo_more prev ab,?_⟩
  rintro n x y hn nn ⟨d,hd,dn,left⟩ ny
  have data := (bo_layer w (ba_ones w) prev).2
  obtain ⟨v,right⟩ := bo_exists w data hn hd
  obtain ⟨u,nu⟩ := data.1 n hn nn
  have uv := bin_add w data hn nn nu ⟨d,hd,dn,right⟩ ny
  exact within_trans w (bsz_scan_le w src data le left right)
    ⟨u,bsz_div_count w prev hn nn nu,an_swap w uv⟩

/-- Fix the full divisor sum at depth i. Whenever the proper divisor
    chain stops at depth s its full sum is at most (i + 1)^s.
    Removing a prime factor decreases the stopping depth by one. -/
theorem bsz_bound_stop (w : rw_marked Q e o f M D P)
    (path : BInStack Q e o (BAOnes Q e) s W)
    (full : BORepeat Q e o (BAOnes Q e) i G) (ij : IntrinsicSum Q i e j) :
    ∃ b, rpow_at Q e o j s b ∧ rc_count Q e o b ∧ ¬ SameRow Q b o ∧
      ∀ n y, rc_count Q e o n → ¬ SameRow Q n o → BSzStop Q e o W n →
        G n y → Within Q e o y b := by
  obtain ⟨hi,data⟩ := bo_layer w (ba_ones w) full
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  have one : G e e := by
    refine full (fun _ H => H e e) (fun _ _ => am_refl) ?_
    exact fun _ _ _ prev _ => bo_initial w (cd_self w (count_one w)) prev
  have unit : ∀ n y, rc_count Q e o n → ¬ SameRow Q n o → SameRow Q n e →
      G n y → Within Q e o y e := by
    intro n y hn nn ne ny
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (data.2.2 n e y e hn nn ne ny one)⟩
  refine (path (fun r H => BInStack Q e o (BAOnes Q e) r H ∧
    ∃ b, rpow_at Q e o j r b ∧ rc_count Q e o b ∧ ¬ SameRow Q b o ∧
      ∀ n y, rc_count Q e o n → ¬ SameRow Q n o → BSzStop Q e o H n →
        G n y → Within Q e o y b) ?_ ?_).2
  · intro r ro
    refine ⟨bin_begin ro,e,rpow_null (cd_axis w hj) ro am_refl,count_one w,am_one_live w,?_⟩
    exact fun n y hn nn stop => unit n y hn nn (bsz_first w hn nn stop)
  rintro r t H ⟨prev,b,pow,hb,nb,ih⟩ rt
  obtain ⟨c,hc,jb⟩ := cd_mul w hj hb
  have nc := aq_live w jb nj nb
  refine ⟨bin_more prev rt,c,rpow_succ pow rt jb,hc,nc,?_⟩
  intro n y hn nn stop ny
  rcases hs_row_cases w n e with ne|nonunit
  · exact within_trans w (unit n y hn nn ne ny) (be_pos w hc nc)
  obtain ⟨p,hp,m,hm,pm⟩ := count_prime_factor w hn nn nonunit
  have nm := fun mo => nn ((am_zero w pm).mpr (.inr mo))
  have mp := aq_comm w pm (cd_axis w hm)
  have lt := cd_drop w hm hp.1 nn mp hp.2.2.1
  have down := bsz_down w (bin_layer w (ba_ones w) prev).2 (bsz_pos w prev)
    hn nn stop hm nm ⟨p,hp.1,mp⟩ lt
  obtain ⟨x,mx⟩ := data.1 m hm nm
  obtain ⟨z,_,jx⟩ := cd_mul w hj (bsz_div_count w full hm nm mx)
  exact within_trans w (bsz_div_step w full hp hm nm pm mx ny ij jx)
    (be_mono w hj (ih m x hm nm down mx) jx jb)

/-- One bound works at every stopped index of this stack. -/
theorem bsz_bound (w : rw_marked Q e o f M D P)
    (path : BInStack Q e o (BAOnes Q e) s W) :
    ∃ b, rc_count Q e o b ∧ ∀ n y, rc_count Q e o n → ¬ SameRow Q n o →
      BSzStop Q e o W n → W n y → Within Q e o y b := by
  obtain ⟨G,full,le⟩ := bsz_bound_cover w path
  obtain ⟨j,sj⟩ := (an_group w).reversible.toProbeSum.total s e
  obtain ⟨b,_,hb,_,bound⟩ := bsz_bound_stop w path full sj
  refine ⟨b,hb,?_⟩
  intro n y hn nn stop ny
  obtain ⟨x,nx⟩ := (bo_layer w (ba_ones w) full).2.1 n hn nn
  exact within_trans w (le n y x hn nn ny nx) (bound n x hn nn stop nx)

#print axioms bsz_bound_cover
#print axioms bsz_bound_stop
#print axioms bsz_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
