import OPBatch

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

/-- Every selected norm enters the product as a whole. -/
theorem op_batch_include (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (prod : OPBatch Q e o a b n u)
    (band : OPResidueBand Q e o n t) (at' : am_mul Q e o a t r)
    (br : IntrinsicSum Q b r z) (zz : am_mul Q e o z z g)
    (ge : IntrinsicSum Q g e h) : CountDvd Q e o h u := by
  refine op_batch_induct prod (fun i v => OPResidueBand Q e o i t → CountDvd Q e o h v)
    ?_ ?_ band
  · rintro i v io _ ⟨ht,nt,l,hl,tl⟩
    exact (nt (ro_proper w (roc_nonnegative w ht) (roc_nonnegative w hl)
      ((ag_rows w am_refl am_refl io).mp tl)).1).elim
  intro i j k x c s v y old ih ij aj bk xx ce sv range
  rcases hs_row_cases w t j with tj|diff
  · have rk := am_congr w at' aj am_refl tj
    have zx := (an_group w).single ((ag_rows w am_refl rk am_refl).mp br) bk
    have gc := am_congr w zz xx zx zx
    have hs := (an_group w).single ((ag_rows w gc am_refl am_refl).mp ge) ce
    exact ⟨v,(op_batch_live w ha hb old).2.1,am_move w sv (am_rev hs) am_refl am_refl⟩
  have hv := (op_batch_live w ha hb old).2.1
  have hj := rc_succ (op_batch_live w ha hb old).1 ij
  have hz := count_add w hb (count_mul w ha hj aj) bk
  exact cd_trans w (ih ((op_band_remove w ij).mpr ⟨range,diff⟩))
    ⟨s,rc_succ (count_mul w hz hz xx) ce,aq_comm w sv (cd_axis w hv)⟩

#print axioms op_batch_include
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
