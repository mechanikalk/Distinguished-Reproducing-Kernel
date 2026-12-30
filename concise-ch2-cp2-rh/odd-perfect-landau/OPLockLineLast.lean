import OPLockLineProduct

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

/-- Read the last position of a second scan even when the
    scan names its endpoint by a different representative. -/
theorem op_lock_line_last (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (batch : OPBatch Q e o g o k u) (kj : SameRow Q k j) :
    ∃ l v x b n, SameRow Q l i ∧ OPBatch Q e o g o l v ∧
      am_mul Q e o g j x ∧ am_mul Q e o x x b ∧ IntrinsicSum Q b e n ∧ am_mul Q e o n v u := by
  refine op_batch_induct batch (fun k u => SameRow Q k j →
    ∃ l v x b n, SameRow Q l i ∧ OPBatch Q e o g o l v ∧
      am_mul Q e o g j x ∧ am_mul Q e o x x b ∧ IntrinsicSum Q b e n ∧ am_mul Q e o n v u)
    ?_ ?_ kj
  · intro k u ko _ kj
    exact (roc_live w hi ij (am_trans (am_rev kj) ko)).elim
  intro l k r x b n v y old _ lk gk or' xx be nv kj
  have rx := (rc_add_zero w am_refl).mp (an_swap w or')
  exact ⟨l,v,x,b,n,rc_injective w lk ij kj,old,am_move w gk am_refl kj rx,xx,be,nv⟩

theorem op_lock_line_zero (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (batch : OPBatch Q e o g o k u) (ko : SameRow Q k o) :
    SameRow Q u e := by
  refine op_batch_induct batch (fun k u => SameRow Q k o → SameRow Q u e) ?_ ?_ ko
  · exact fun _ _ _ ue _ => ue
  intro i j r x b n v y old _ ij _ _ _ _ _ jo
  exact (roc_live w (op_batch_live w hg (rc_null am_refl) old).1 ij jo).elim

/-- At a single index the shifted input is (zt+2)j. Its
    quadratic term vanishes modulo the square of p. -/
theorem op_lock_line_norm (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (pp : am_mul Q e o p p a) (hz : rc_count Q e o z) (pz : CountDvd Q e o p z)
    (hj : rc_count Q e o j) (dj : am_mul Q e o d j x)
    (xx : am_mul Q e o x x b) (be : IntrinsicSum Q b e n) (zb : am_mul Q e o z b c)
    (ht : rc_count Q e o t) (zt : am_mul Q e o z t s) (sd : IntrinsicSum Q s d g)
    (gj : am_mul Q e o g j y) (yy : am_mul Q e o y y h) (he : IntrinsicSum Q h e m) :
    ∃ r v, am_mul Q e o t c r ∧ IntrinsicSum Q n r v ∧ CongruentCount Q e o a m v := by
  have hx := count_mul w (rc_succ (count_one w) two) hj dj
  have hb := count_mul w hx hx xx
  have hs := count_mul w hz ht zt
  obtain ⟨r,v,l,k,sb,nr,sj,ll,vk⟩ := op_lift_expand w two hs sd hj ((ri_double w two).mp dj)
    gj xx be yy he
  have pl := cd_trans w (cd_trans w pz ⟨t,ht,zt⟩) ⟨j,hj,sj⟩
  obtain ⟨i,hi,ai⟩ := op_pair_dvd w hp (count_mul w hs hj sj) pl pl pp ll
  have hv := count_add w (rc_succ hb be) (count_mul w hs hb sb) nr
  exact ⟨r,v,op_reassociate w (aq_comm w zt (cd_axis w ht)) zb sb,nr,
    residue_symm (residue_add_multiple w hv (count_mul w hp hp pp) (aq_live w pp np np) hi ai vk)⟩

#print axioms op_lock_line_last
#print axioms op_lock_line_zero
#print axioms op_lock_line_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
