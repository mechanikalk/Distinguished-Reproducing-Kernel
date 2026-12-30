import BPyBand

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Read the same cell before and after inserting a point. Its position
    is subtracted from the position sum. The remaining count drops by one
    and the second difference of the signed total increases by one. -/
def BPyStep (Q : X → X → Prop) (e o A B p : X) (F G : X → X → Prop) (x y : X) : Prop :=
  ∃ a s b u t v z, BARead Q e o A B p F a s ∧ BARead Q e o A B p (BVInsert Q F x y) b u ∧
    BVCell Q e o p x y t ∧ IntrinsicSum Q b e a ∧ IntrinsicSum Q u t s ∧
    BGdJump Q e o (BOTotal Q e o G) p v ∧
    BGdJump Q e o (BOTotal Q e o (BODiv Q e o G)) p z ∧
    IntrinsicSum Q a v p ∧ IntrinsicSum Q b z p ∧ IntrinsicSum Q v e z

theorem bpy_step (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (list : BVList Q e o A B i F) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (pt : BUPoint Q e o A B x y) (fresh : BVFresh Q F x) :
    BVOutside Q e o (fun p => BPyStep Q e o A B p F G x y) := by
  refine bv_map (bv_join w (ba_remove w hA hB list pt fresh)
    ((bv_fit w hA hB mask nh list path).mpr am_refl)) ?_
  rintro p hp ⟨remove,_,⟨m,a,s,pp,read,ae⟩,rule⟩
  obtain ⟨b,u,t,br,cell,be,ut⟩ := remove a s ⟨m,pp,read⟩
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨v,gv⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨z,vz⟩ := (an_group w).reversible.toProbeSum.total v e
  have gz := bo_prime_step w data unit hp gv vz
  obtain ⟨l,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  obtain ⟨c,ac⟩ := (an_group w).reversible.toProbeSum.total a v
  have cp := (an_group w).cancel (an_swap w (bp_swap w ae (rule v l gv ep) ac)) ep am_refl
  have av := (ag_rows w am_refl am_refl cp).mp ac
  exact ⟨a,s,b,u,t,v,z,⟨m,pp,read⟩,br,cell,be,ut,(bgd_jump w data hp gv).mpr am_refl,
    (bgd_jump w (bo_repeat_data w data) hp gz).mpr am_refl,av,az_rotate w be (an_swap w vz) av,vz⟩

#print axioms BPyStep
#print axioms bpy_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
