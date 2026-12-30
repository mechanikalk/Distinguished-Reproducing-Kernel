import OPFocusUnit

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


/-- If z covers J², using z+J+1 contributions forces the same
    power supplying p to have prime length and sum exactly p. -/
theorem op_focus_exact {H W J V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hW : rc_count Q e o W)
    (wd : am_mul Q e o W d J) (jj : am_mul Q e o J J V)
    (hz : rc_count Q e o z) (vz : Within Q e o V z)
    (zj : IntrinsicSum Q z J g) (ge : IntrinsicSum Q g e H)
    (hp : CountPrime Q e o p) (focus : OPFocus Q e o d p m q v W J H) :
    ∃ r k a h b n l i L C c U y, CountPrime Q e o r ∧ CountDvd Q e o r m ∧
      rpow_at Q e o r k a ∧ DivisorRead Q e o a h b ∧ SameRow Q b p ∧
      am_mul Q e o a n m ∧ (¬ CountDvd Q e o r n) ∧ DivisorRead Q e o n l i ∧
      SameRow Q i v ∧ Smaller Q e o z k ∧ IntrinsicSum Q k e L ∧ CountPrime Q e o L ∧
      CountDvd Q e o C n ∧ DivisorRead Q e o C c U ∧ rpow_at Q e o r y U ∧
      OPFocusRows Q e o d r C H ∧ ∃ F, am_mul Q e o W p F ∧ Within Q e o v F := by
  obtain ⟨r,k,a,h,b,n,l,i,j,x,Y,T,C,c,U,y,hr,rm,pow,power,an',free,base,hj,pj,
    small,ji,_,_,ht,_,yt,_,cn,scan,uy,ru,rows,F,wp,vf⟩ := focus
  obtain ⟨ha,_,_⟩ := count_read_counts w power.2
  obtain ⟨hn,_,hi⟩ := count_read_counts w base.2
  have nj : ¬ SameRow Q j o := fun jo =>
    (divisor_prefix_live w ha power.2 power.1).2 ((am_zero w pj).mpr (.inr jo))
  have ni := (divisor_prefix_live w hn base.2 base.1).2
  have nv : ¬ SameRow Q v o := fun vo => ((am_zero w ji).mp vo).elim nj ni
  have hv := count_mul w hj hi ji
  have nw : ¬ SameRow Q W o := fun wo =>
    read_no_back w (show Smaller Q e o o v from
      ⟨v,hv,nv,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩)
      (within_trans w vf ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((am_zero w wp).mpr (.inl wo))⟩)
  have uv := cd_trans w uy (cd_trans w ⟨T,ht,yt⟩ ⟨j,hj,aq_comm w ji (cd_axis w hi)⟩)
  have zk := op_focus_growth w two hW nw wd wp vf hp hr pow power hj pj nv uv ru scan rows
    z hz zj ⟨e,count_one w,ge⟩
  have hJ := count_mul w hW (rc_succ (count_one w) two) wd
  obtain ⟨L,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨u,hu,nu,zu⟩ := id zk
  have vk := within_trans w vz ⟨u,hu,zu⟩
  have hl := op_focus_prime w hr pow power hp hj pj hJ small jj vk ke
  have nj' : ¬ SameRow Q J o := fun jo =>
    ((am_zero w wd).mp jo).elim nw (roc_live w (count_one w) two)
  have jv := divisor_within w hJ
    (show ¬ SameRow Q V o from fun vo => ((am_zero w jj).mp vo).elim nj' nj') ⟨J,hJ,jj⟩
  obtain ⟨s,hs,_,js⟩ := small
  have jk := within_trans w ⟨s,hs,js⟩ (within_trans w jv vk)
  have je := op_focus_unit w hr pow power hj ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩ ke hl
    (op_limit_strict w hj hl.1 jk ⟨e,count_one w,am_one_live w,ke⟩)
  exact ⟨r,k,a,h,b,n,l,i,L,C,c,U,y,hr,rm,pow,power,
    am_congr w pj (am_one_right w (cd_axis w hp.1)) am_refl je,an',free,base,
    am_congr w am_one_left ji (am_rev je) am_refl,⟨u,hu,nu,zu⟩,ke,hl,cn,scan,ru,rows,F,wp,vf⟩

#print axioms op_focus_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
