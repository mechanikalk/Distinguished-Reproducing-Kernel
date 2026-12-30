import BBReturn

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The count c of surviving affine cells fixes both the layer value v
    and the original trace a. The latter governs all positive inputs,
    including all higher powers on this same prime direction. -/
def BSpColumn (Q : X → X → Prop) (e o A B h i : X) (H G : X → X → Prop) (p : X) : Prop :=
  ¬ CountDvd Q e o p h ∧
  ∃ m c s v a g I, am_mul Q e o p p m ∧ CountRead Q e o (BVLeft Q e o A B p H) m c s ∧
    G p v ∧ IntrinsicSum Q c v p ∧ BUCoeff Q e o A B h p a ∧ IntrinsicSum Q a i v ∧
    am_mul Q e o p h g ∧ BORepeat Q e o (BUCoeff Q e o A B g) i I ∧
    BEFilter Q e o p a G I

theorem bsp_marked (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (marks : BVList Q e o A B i H) :
    BVOutside Q e o (BSpColumn Q e o A B h i H G) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have fit := (bv_fit w hA hB mask nh marks path).mpr am_refl
  refine bv_map (bv_join w (bv_keep hh nh) fit) ?_
  rintro p hp ⟨keep,R,⟨m,c,s,pp,read,ce⟩,rule⟩
  obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨v,pv⟩ := (bo_layer w src path).2.1 p hp.1 hp.2.1
  obtain ⟨t,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  have vc := az_difference w (rule v t pv ep) ep (an_swap w ce)
  obtain ⟨g,hg,ph⟩ := cd_mul w hp.1 hh
  obtain ⟨I,other,formula⟩ := be_walk w src (bu_data w (bu_law w hA hB hg)) hp.1 hp.2.1
    (src.2.1 p a hp.1 hp.2.1 pa) (be_column w hA hB hh hp keep ph pa).2 path
  exact ⟨keep,m,c,s,v,a,g,I,pp,read,pv,an_swap w vc,pa,
    bo_prime w src one path hp pa pv,ph,other,formula⟩

#print axioms BSpColumn
#print axioms bsp_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
