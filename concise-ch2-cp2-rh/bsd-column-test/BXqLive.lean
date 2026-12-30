import BMcPair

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
variable {A B h : X} {F G : X → X → Prop}

/-- Test precisely the prime divisors of this positive period. -/
theorem bxq_split (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    (∃ p x, CountPrime Q e o p ∧ CountDvd Q e o p t ∧ F p x ∧ SameRow Q x o) ∨
    (∀ p, CountPrime Q e o p → CountDvd Q e o p t → ∀ x, F p x → ¬ SameRow Q x o) := by
  refine count_prime_induction w ht nt (fun i =>
    (∃ p x, CountPrime Q e o p ∧ CountDvd Q e o p i ∧ F p x ∧ SameRow Q x o) ∨
    (∀ p, CountPrime Q e o p → CountDvd Q e o p i → ∀ x, F p x → ¬ SameRow Q x o)) ?_ ?_
  · intro i ie
    refine .inr ?_
    intro p hp pi'
    have pe := cd_move w pi' am_refl ie
    exact (bsp_avoid_unit w e p hp pe pe).elim
  intro p i n hp hi _ prev pi'
  have div : CountDvd Q e o i n := ⟨p,hp.1,aq_comm w pi' (cd_axis w hi)⟩
  rcases prev with ⟨q,x,hq,qi,qx,xo⟩|old
  · exact .inl ⟨q,x,hq,cd_trans w qi div,qx,xo⟩
  obtain ⟨x,px⟩ := data.1 p hp.1 hp.2.1
  rcases hs_row_cases w x o with xo|nx
  · exact .inl ⟨p,x,hp,⟨i,hi,pi'⟩,px,xo⟩
  refine .inr ?_
  intro q hq qn y qy yo
  rcases count_euclid w hq hp.1 hi pi' qn with qp|qi
  · exact nx (am_trans (am_rev (data.2.2 q p y x hq.1 hq.2.1
      (bhc_prime w hq hp qp) qy px)) yo)
  exact old q hq qi y qy yo

/-- Nonvanishing on the surviving prime rows lets the entire period
    serve the original coefficient at depth zero. The same magnitude
    estimate survives every omission supported on b. -/
theorem bxq_live (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (hk : rc_count Q e o k) :
    (∃ p x, CountPrime Q e o p ∧ ¬ CountDvd Q e o p b ∧
      BUCoeff Q e o A B h p x ∧ SameRow Q x o) ∨ BMcJoint Q e o (BUCoeff Q e o A B h) b k := by
  have data := (bu_reading w hA hB mask).1
  have path : BORepeat Q e o (BUCoeff Q e o A B h) o (BUCoeff Q e o A B h) :=
    bo_begin am_refl
  obtain ⟨r,hr,nr,ready⟩ := bmc_ready w hA hB mask nh path
  obtain ⟨s,hs,br⟩ := cd_mul w hb hr
  have ns := aq_live w br nb nr
  have rs : CountDvd Q e o r s := ⟨b,hb,aq_comm w br (cd_axis w hr)⟩
  have bs : CountDvd Q e o b s := ⟨r,hr,br⟩
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  obtain ⟨q,hq,four⟩ := cd_mul w hp hp
  obtain ⟨l,ke⟩ := plus k e
  obtain ⟨d,hd,ql⟩ := cd_mul w hq (rc_succ hk ke)
  obtain ⟨u,su⟩ := plus s e
  have hu := rc_succ hs su
  have nu := roc_live w hs su
  obtain ⟨v,uu⟩ := plus u u
  have hv := count_add w hu hu uu
  have nv := aq_live w ((ri_double w two).mpr uu) (ri_two_live w two) nu
  obtain ⟨g,hg,qv⟩ := cd_mul w hq hv
  obtain ⟨z,hz,qg⟩ := cd_mul w hq hg
  obtain ⟨a,ha,zd⟩ := cd_mul w hz hd
  obtain ⟨c,hc,aa⟩ := cd_mul w ha ha
  obtain ⟨t,m,_,ht,nt,clean,scan,cm,it⟩ := bmc_period w hs ns hc
  obtain ⟨hm,nm⟩ := bge_scan w ht nt scan
  rcases bxq_split w data ht nt with ⟨P',x,hP,Pt,Px,xo⟩|live
  · exact .inl ⟨P',x,hP,fun Pb => clean P' hP Pt (cd_trans w Pb bs),Px,xo⟩
  have at' := ready s hs ns rs t m ht nt clean live scan
  obtain ⟨_,hw,tu⟩ := cd_mul w ht hu
  have applyTo : ∀ I, BOData Q e o I →
      (∀ n x, BSpAvoid Q e o s n → BUCoeff Q e o A B h n x → I n x) →
      BMcPeaks Q e o I k := by
    intro I out retain
    exact bmc_peaks w out hw (aq_live w tu nt nu) hv nv hk ke two four ql qv qg zd
      (bmc_cover w data out retain hs ns ht nt hm nm ha aa cm it at' su uu tu)
  refine .inr ⟨applyTo _ data (fun _ _ _ hit => hit),?_⟩
  intro j hj nj jb
  refine applyTo _ (bsp_rough_data w data hj nj) ?_
  intro n x avoid hit
  exact .inr ⟨fun P hP Pn Pj => avoid P hP Pn (cd_trans w Pj (cd_trans w jb bs)),hit⟩

#print axioms bxq_split
#print axioms bxq_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
