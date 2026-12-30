import BPContact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n b x z r t h U m u v l L B s : X}

/-- The two squares together give twice the sum of z and x + 1.
    The mixed term then supplies the same offset in each copy. -/
theorem bc_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (eb : IntrinsicSum Q e b z)
    (xr : IntrinsicSum Q x n r) (zt : IntrinsicSum Q z n t)
    (xx : IntrinsicSum Q x x h) (hz : IntrinsicSum Q h z U)
    (mm : am_mul Q e o m m U) (uu : am_mul Q e o u u t) (mu : am_mul Q e o m u v)
    (ml : IntrinsicSum Q m u l) (ll : am_mul Q e o l l L)
    (rb : IntrinsicSum Q r v B) (bB : IntrinsicSum Q b B s) : IntrinsicSum Q s s L := by
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  obtain ⟨_,ml',_⟩ := am_total w (ad_axis w mm) l
  obtain ⟨_,ul,_⟩ := am_total w (ad_axis w uu) l
  have left := ag_distrib w ml mm mu ml'
  have right := ag_distrib w (an_swap w ml) uu (aq_comm w mu (ad_axis w uu)) ul
  obtain ⟨_,ut⟩ := add U t
  obtain ⟨_,vv⟩ := add v v
  have split := bp_grid w left right (ad_right w grp ml ml' ul ll) ut vv
  obtain ⟨y,xe⟩ := add x e
  obtain ⟨_,zy⟩ := add z y
  have yr := defect_assoc w xe two xr
  have br := az_rotate w (an_swap w eb) (an_swap w yr) zy
  have step := defect_assoc w br rb bB
  obtain ⟨_,hn⟩ := add h n
  obtain ⟨_,zz⟩ := add z z
  have yy := bp_grid w xx two hn xe xe
  have pair := bp_grid w hz (an_swap w zt) ut hn zz
  have both := bp_grid w yy zz pair (an_swap w zy) (an_swap w zy)
  exact bp_grid w both vv split step step

#print axioms bc_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
