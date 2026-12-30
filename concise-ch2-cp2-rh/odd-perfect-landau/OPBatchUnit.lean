import OPBatchExtract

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

/-- A whole norm above the cutoff is retained exactly at an immediate
    image. Proper pieces of many norms need not provide such an image. -/
theorem op_batch_unit (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (prod : OPBatch Q e o a b n u)
    (proj : OPBandProjector Q e o m v) (hl : rc_count Q e o l)
    (le : IntrinsicSum Q l e v) (gcd : CountGCD Q e o l u g)
    (band : OPResidueBand Q e o n j) (aj : am_mul Q e o a j k)
    (bk : IntrinsicSum Q b k x) (nx : ¬ SameRow Q x o) (xm : Within Q e o x m)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e s) :
    CountDvd Q e o s g ↔ Smaller Q e o m s ∧ CountCover Q e o s := by
  have hx := count_add w hb (count_mul w ha band.1 aj) bk
  have hc := count_mul w hx hx xx
  have hs := rc_succ hc ce
  have unit := op_projector_unit w proj hx nx xm xx ce
  constructor
  · intro sg
    obtain ⟨q,hq,sq⟩ := cd_trans w sg gcd.2.1
    exact unit.mp (residue_symm (residue_add_multiple w (count_one w) hs
      (roc_live w hc ce) hq sq (an_swap w le)))
  intro prime
  exact count_greatest w gcd hs
    (residue_gap_dvd w hs hl (an_swap w le) (residue_symm (unit.mpr prime)))
    (op_batch_include w ha hb prod band aj bk xx ce)

#print axioms op_batch_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
