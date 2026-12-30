import BLLayer
import BLSquare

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- At every prime power the drop in weight on passing to the next
    depth is the old weight at the preceding power. -/
theorem bl_power (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (hp : CountPrime Q e o p) (power : rpow_at Q e o p k d)
    (pd : am_mul Q e o p d b) (fd : BLWeight Q e o F d u)
    (gb : BLWeight Q e o (BODiv Q e o F) b v) (fb : BLWeight Q e o F b t) :
    IntrinsicSum Q u v t := by
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp power p).1 am_refl)
  have hb := count_mul w hp.1 hd pd
  have nb := aq_live w pd hp.2.1 nd
  have coeff := bl_data w (bo_repeat_data w data)
  have old := bo_repeat_data w coeff
  obtain ⟨a,ad⟩ := old.1 d hd nd
  obtain ⟨c,cb⟩ := old.1 b hb nb
  have pass := bl_shift w data unit
  exact (ag_rows w (pass d a u hd nd ad fd) am_refl (pass b c t hb nb cb fb)).mp
    (bv_power w coeff hp power pd ad gb cb)

#print axioms bl_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
