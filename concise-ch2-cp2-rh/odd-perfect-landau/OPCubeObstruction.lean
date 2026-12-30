import OPCubeFar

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

/-- The modulus can exceed any prescribed bound, divide the
    input and put every prime factor in its unit class, even
    for a composite norm with no prime through that bound. -/
theorem op_cube_obstruction (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hm : rc_count Q e o m) :
    ∃ k r a x u b g v s, rpow_at Q e o d k r ∧ Smaller Q e o m r ∧
      rc_count Q e o a ∧ rpow_at Q e o a r x ∧ rc_count Q e o x ∧
      CountDvd Q e o d x ∧ Smaller Q e o m x ∧ am_mul Q e o x x u ∧
      IntrinsicSum Q u e b ∧ (¬ CountPrime Q e o b) ∧
      am_mul Q e o l r g ∧ Smaller Q e o m g ∧ CountDvd Q e o g x ∧
      am_mul Q e o g g v ∧ am_mul Q e o g v s ∧ Within Q e o s u ∧
      (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b) ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p b →
        Smaller Q e o g p ∧ CongruentCount Q e o g p e := by
  obtain ⟨k,r,h,a,x,u,b,pow,mr,ha,ax,hx,nx,dx,_,dr,rr,rh,mx,xx,ue,comp⟩ :=
    op_cube_norm_far w two hm
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hr := rpow_count ax
  have nr : ¬ SameRow Q r o := by
    obtain ⟨i,hi,ni,mi⟩ := id mr
    exact fun ro => ni (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hi)
      ((ag_rows w am_refl am_refl ro).mp mi)).2
  obtain ⟨g,hg,lr⟩ := cd_mul w hl hr
  have ng := aq_live w lr (roc_live w ht four) nr
  have rg : CountDvd Q e o r g := ⟨l,hl,aq_comm w lr (cd_axis w hr)⟩
  have mg := (op_bound w hg hm).resolve_left (fun gm =>
    read_no_back w mr (within_trans w (divisor_within w hr ng rg) gm))
  have lh := op_pair_dvd w hd hr dr dr (op_four w two three four) rr
  have ga := op_pair_dvd w hr hr lh (cd_self w hr) lr
    (aq_comm w rh (cd_axis w (count_mul w hr hr rr)))
  obtain ⟨j,hj,je⟩ := (rc_cases hr).resolve_left nr
  obtain ⟨z,_,az,_⟩ := rpow_total w (cd_axis w ha) hj
  have gx := cd_trans w ga ⟨z,op_period_power_count w ha az,(rpow_step w az je).mp ax⟩
  have odd : ¬ CountDvd Q e o d b := by
    intro db
    obtain ⟨i,hi,di⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩) db ue
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hi di).1)
  have each : ∀ p, CountPrime Q e o p → CountDvd Q e o p b →
      Smaller Q e o g p ∧ CongruentCount Q e o g p e := by
    intro p hp pb
    have pg := op_power_class w two three four hp (fun dp => odd (cd_trans w dp pb))
      ha pow ax xx ue pb lr
    obtain ⟨i,hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
    have ni : ¬ SameRow Q i o := fun io =>
      hp.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
    have gi := residue_gap_dvd w hg hi (an_swap w ie) (residue_symm pg)
    exact ⟨(op_bound w hp.1 hg).resolve_left (fun hpg =>
      read_no_back w ⟨e,count_one w,am_one_live w,ie⟩
        (within_trans w hpg (divisor_within w hg ni gi))),pg⟩
  have hu := count_mul w hx hx xx
  have ne : ¬ SameRow Q b e := fun be => aq_live w xx nx nx
    (rc_injective w ue ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 be)
  obtain ⟨p,hp,pb⟩ := count_prime_factor w (rc_succ hu ue) (roc_live w hu ue) ne
  obtain ⟨v,hv,gg⟩ := cd_mul w hg hg
  obtain ⟨s,hs,gv⟩ := cd_mul w hg hv
  have su := (op_bound w hs hu).resolve_right (fun us => comp
    ((op_cube_test w hx xx ue hg ng gx gg gv us).mpr ⟨p,hp,pb,(each p hp pb).2⟩))
  exact ⟨k,r,a,x,u,b,g,v,s,pow,mr,ha,ax,hx,dx,mx,xx,ue,comp,lr,mg,gx,gg,gv,su,⟨p,hp,pb⟩,each⟩

#print axioms op_cube_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
