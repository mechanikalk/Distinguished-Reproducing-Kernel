import BQColumn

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
variable {K L : X → X → X → Prop}


variable {g h A B D' E F G H J N R S T U V W Y Z : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- The live first coefficient, also at primes for which the column
    argument is not supplied as a Gaussian norm. -/
theorem bq_unique (w : rw_marked Q e o f M D P)
    (rp : Aligned Q e p) (rz : Aligned Q e z)
    (ep : IntrinsicSum Q e p q) (qz : IntrinsicSum Q q z T) :
    HVAt Q (HVNext Q e o (HVId e o) p) z z a b ↔ SameRow Q a T ∧ SameRow Q b e := by
  have grp := an_group w
  obtain ⟨u,h,v,g,U,H,V,G,path,tr,delta⟩ := bq_column w rp rz ep qz
  refine ⟨?_,fun ⟨at',be⟩ => ⟨u,h,v,g,U,H,V,G,path,(ag_rows w am_refl am_refl at').mpr tr,
    (ag_rows w am_refl am_refl be).mpr delta⟩⟩
  obtain ⟨_,_,_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨one,_,hu,left⟩,two,_,gv,right⟩ := path
  rintro ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨one',_,hu',left'⟩,two',_,gv',right'⟩,tr',delta'⟩
  have uu := (hj_step_unique w one' one am_refl am_refl).1
  have gg := (hj_step_unique w two' two am_refl am_refl).2
  have dU := (hj_step_unique w left' left am_refl (grp.single hu' hu)).1
  have dG := (hj_step_unique w right' right am_refl (grp.single gv' gv)).2
  exact ⟨grp.single ((ag_rows w uu gg am_refl).mp tr') tr,
    grp.single ((ag_rows w dU dG am_refl).mp delta') delta⟩

theorem bq_center (w : rw_marked Q e o f M D P)
    (rp : Aligned Q e p) (rz : Aligned Q e z)
    (ep : IntrinsicSum Q e p q) :
    BIShift Q e o (HVNext Q e o (HVId e o) p) z e N ↔ IntrinsicSum Q N z o := by
  have grp := an_group w
  obtain ⟨T,qz⟩ := grp.reversible.toProbeSum.total q z
  have zero := (grp.reversible.toProbeSum.zero (ra_origin w) q).2
  have law := bq_shift (F:=N) w rp rz ep qz am_unit am_one_left am_one_left (an_swap w ep)
  refine law.trans ⟨fun nt => az_difference w (an_swap w nt) zero qz,?_⟩
  exact fun nz => an_swap w (defect_assoc w qz (an_swap w nz) zero)

#print axioms bq_unique
#print axioms bq_center
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
