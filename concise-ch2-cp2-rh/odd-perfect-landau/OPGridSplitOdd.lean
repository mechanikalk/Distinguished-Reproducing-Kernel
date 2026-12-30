import OPGridTail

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

/-- Split the odd part one prime step at a time. Division of the
    predecessor by four decides where to put the new factor. -/
theorem op_grid_split_odd (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (odd : ¬ CountDvd Q e o d x) :
    ∃ a v, OPSilent Q e o a ∧ rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ am_mul Q e o a v x ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p v → CongruentCount Q e o l p e := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  refine count_prime_induction w hx nx (fun x => (¬ CountDvd Q e o d x) →
    ∃ a v, OPSilent Q e o a ∧ rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ am_mul Q e o a v x ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p v → CongruentCount Q e o l p e)
    ?_ ?_ odd
  · intro y ye _
    refine ⟨e,e,op_silent_unit w,count_one w,am_one_live w,
      am_move w am_one_left am_refl am_refl (am_rev ye),?_⟩
    rintro p hp ⟨k,hk,pk⟩
    exact (hp.2.2.1 (factor_one w hp.1 hk pk).1).elim
  intro p y z hp hy _ ih py oz
  have yp := aq_comm w py (cd_axis w hy)
  have oy : ¬ CountDvd Q e o d y := fun dy => oz (cd_trans w dy ⟨p,hp.1,yp⟩)
  obtain ⟨a,v,ha,hv,nv,av,all⟩ := ih oy
  obtain ⟨r,hr,re⟩ := (rc_cases hp.1).resolve_left hp.2.1
  rcases cd_decide w hl hr with ⟨k,hk,lk⟩|miss
  · have pe := residue_symm (residue_add_multiple w (count_one w) hl nl hk lk (an_swap w re))
    obtain ⟨u,hu,vp⟩ := cd_mul w hv hp.1
    refine ⟨a,u,ha,hu,aq_live w vp nv hp.2.1,op_reassociate w av vp yp,?_⟩
    intro q hq qu
    rcases count_euclid w hq hv hp.1 vp qu with qv|⟨i,hi,qi⟩
    · exact all q hq qv
    have ie := (hp.2.2.2 q i hq.1 hi qi).resolve_left hq.2.2.1
    have pq := am_congr w qi (am_one_right w (cd_axis w hq.1)) am_refl ie
    exact residue_trans w hl (residue_of_row w hl nl hq.1 (am_rev pq)) pe
  have op' : ¬ CountDvd Q e o d p := fun dp => oz (cd_trans w dp ⟨y,hy,py⟩)
  have silent : ¬ TurnRoot Q e o p := fun root =>
    miss (residue_gap_dvd w hl hr (an_swap w re)
      (residue_symm (op_odd_divisor_class w two three four hp.1 op' root)))
  obtain ⟨u,_,pa⟩ := cd_mul w hp.1 ha.1
  exact ⟨u,v,op_silent_mul w (op_silent_prime w hp silent) ha pa,hv,nv,am_compose w pa av py,all⟩

#print axioms op_grid_split_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
