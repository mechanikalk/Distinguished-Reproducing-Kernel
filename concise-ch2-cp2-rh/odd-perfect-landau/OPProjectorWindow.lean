import OPProjectorGap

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

/-- At arbitrarily large even inputs the same nonzero reading persists
    at every endpoint across any prescribed width, even with the norm
    composite and the unit reading absent throughout. -/
theorem op_projector_window (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hb : rc_count Q e o b) :
    ∃ s a x c n j v, am_mul Q e o b b s ∧ IntrinsicSum Q s e a ∧
      rc_count Q e o x ∧ Smaller Q e o b x ∧ Smaller Q e o a x ∧ CountDvd Q e o d x ∧
      am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧ IntrinsicSum Q x b j ∧
      (¬ CountPrime Q e o n) ∧ OPBandProjector Q e o x v ∧ (¬ CountDvd Q e o n v) ∧
      ∀ m u, Within Q e o x m → Within Q e o m j → OPBandProjector Q e o m u →
        (¬ CountDvd Q e o n u) ∧ (¬ CongruentCount Q e o n u e) ∧ CongruentCount Q e o n v u := by
  obtain ⟨s,hs,bb⟩ := cd_mul w hb hb
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,se⟩ := plus s e
  obtain ⟨g,five⟩ := plus l e
  obtain ⟨i,ten⟩ := plus g g
  obtain ⟨x,c,n,p,q,_,_,_,hx,tx,dx,xx,ce,composite,hp,xp,_,hq,pq,_⟩ :=
    op_partial w two three four five ten (rc_succ hs se)
  have bx := (op_bound w hx hb).resolve_left (fun xb => read_no_back w tx
    (within_trans w xb (within_trans w (count_square_bound w hb bb) ⟨e,count_one w,se⟩)))
  have nx : ¬ SameRow Q x o := by
    intro xo
    obtain ⟨k,hk,nk,bk⟩ := id bx
    exact nk (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hk)
      ((ag_rows w am_refl am_refl xo).mp bk)).2
  obtain ⟨j,xb⟩ := plus x b
  obtain ⟨k,hk,_,tk⟩ := id tx
  have pn : CountDvd Q e o p n := ⟨q,hq,pq⟩
  have jp := op_projector_gap w hb bb se hx ⟨k,hk,tk⟩ xb xx ce hp xp pn
  obtain ⟨v,proj⟩ := op_projector_exists w hx
  have same : Within Q e o x x := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  refine ⟨s,a,x,c,n,j,v,bb,se,hx,bx,tx,dx,xx,ce,xb,composite,proj,
    (op_projector_nonzero w proj hx nx same xx ce).mpr ⟨p,hp,xp,pn⟩,?_⟩
  intro m u xm mj other
  have mp := (op_bound w hp.1 (op_projector_live w other).1).resolve_left
    (fun pm => read_no_back w jp (within_trans w pm mj))
  exact ⟨(op_projector_transfer w other hx nx xm xx ce hp xp pn).mpr mp,
    fun hit => composite ((count_image_prime w (rc_succ (count_mul w hx hx xx) ce)
      (roc_live w (count_mul w hx hx xx) ce)).mpr ((op_projector_unit w other hx nx xm xx ce).mp hit).2),
    op_projector_stable w proj other hx nx same xm xx ce hp xp mp pn⟩

#print axioms op_projector_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
