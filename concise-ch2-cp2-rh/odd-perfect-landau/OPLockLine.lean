import OPLockLineScan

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

/-- The products at shifts zero and one determine every shifted
    product modulo the same square. The order avoids subtraction. -/
theorem op_lock_line (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (pp : am_mul Q e o p p a) (hz : rc_count Q e o z) (pz : CountDvd Q e o p z)
    (ht : rc_count Q e o t) (zt : am_mul Q e o z t s)
    (zd : IntrinsicSum Q z d g) (sd : IntrinsicSum Q s d h)
    (base : OPBatch Q e o d o k u) (unit : OPBatch Q e o g o k v) (scan : OPBatch Q e o h o k y)
    (tu : am_mul Q e o t u i) (tv : am_mul Q e o t v j)
    (uy : IntrinsicSum Q u j b) (yi : IntrinsicSum Q y i c) : CongruentCount Q e o a c b := by
  have ha := count_mul w hp hp pp
  have na := aq_live w pp np np
  have hu := (op_batch_live w (rc_succ (count_one w) two) (rc_null am_refl) base).2.1
  obtain ⟨l,_,_,line⟩ := op_lock_line_scan w two hp np pp hz pz base
  obtain ⟨r,m,er,ur,vm⟩ := line e z g k v (count_one w) (am_one_right w (cd_axis w hz))
    zd am_refl unit
  obtain ⟨q,n,tl,uq,yn⟩ := line t s h k y ht zt sd am_refl scan
  have rl := am_congr w er am_one_left am_refl am_refl
  have tr := am_move w tl am_refl (am_rev rl) am_refl
  obtain ⟨f',_,tm⟩ := cd_mul w ht (residue_counts w ha vm).2
  have iq := ag_distrib w ur tu tr tm
  obtain ⟨x,ni⟩ := (an_group w).reversible.toProbeSum.total n i
  have uf := az_rotate w uq (an_swap w iq) ni
  have jf := residue_mul_right w ha na vm ht
    (aq_comm w tv (cd_axis w (residue_counts w ha vm).1))
    (aq_comm w tm (cd_axis w (residue_counts w ha vm).2))
  exact residue_trans w ha (residue_add_right w ha na yn (count_mul w ht hu tu) yi ni)
    (residue_symm (residue_add_right w ha na jf hu (an_swap w uy) (an_swap w uf)))

/-- Test square divisibility at any shift using only the two
    initial products and the shift index. -/
theorem op_lock_line_test (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (pp : am_mul Q e o p p a) (hz : rc_count Q e o z) (pz : CountDvd Q e o p z)
    (ht : rc_count Q e o t) (zt : am_mul Q e o z t s)
    (zd : IntrinsicSum Q z d g) (sd : IntrinsicSum Q s d h)
    (base : OPBatch Q e o d o k u) (unit : OPBatch Q e o g o k v) (scan : OPBatch Q e o h o k y)
    (tu : am_mul Q e o t u i) (tv : am_mul Q e o t v j) (uy : IntrinsicSum Q u j b) :
    CountDvd Q e o a y ↔ CongruentCount Q e o a b i := by
  have ha := count_mul w hp hp pp
  have hd := rc_succ (count_one w) two
  have hu := (op_batch_live w hd (rc_null am_refl) base).2.1
  have hh := count_add w (count_mul w hz ht zt) hd sd
  have hy := (op_batch_live w hh (rc_null am_refl) scan).2.1
  obtain ⟨c,yi⟩ := (an_group w).reversible.toProbeSum.total y i
  have cb := op_lock_line w two hp np pp hz pz ht zt zd sd base unit scan tu tv uy yi
  constructor
  · rintro ⟨r,hr,ar⟩
    exact residue_symm (residue_trans w ha (residue_add_multiple w (count_mul w ht hu tu) ha
      (aq_live w pp np np) hr ar (an_swap w yi)) cb)
  intro bi
  exact residue_gap_dvd w ha hy (an_swap w yi) (residue_symm (residue_trans w ha cb bi))

#print axioms op_lock_line
#print axioms op_lock_line_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
