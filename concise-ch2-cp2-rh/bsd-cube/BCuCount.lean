import BCuDouble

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ u₁ v₁ t₁ p₁ q₁ s₁ : X}

/-- An independent choice doubles the number of corners, including
    the one empty corner. Each affine corner has both coordinates. -/
theorem bcu_count (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e p) (pick : BVPick Q e o A B s C F) :
    ∃ G i n, BCuCorners Q e o A B s C F G ∧ BCuList Q e o A B i G ∧
      IntrinsicSum Q i e n ∧ rpow_at Q e o p s n := by
  refine pick (fun s C F => ∃ G i n, BCuCorners Q e o A B s C F G ∧
    BCuList Q e o A B i G ∧ IntrinsicSum Q i e n ∧ rpow_at Q e o p s n) ?_ ?_
  · intro i io
    exact ⟨fun _ _ => False,o,e,fun _ start _ => start i io,bcu_empty am_refl,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1,
      (rpow_zero_iff w (cd_axis w (rc_succ (count_one w) two)) io).mpr am_refl⟩
  rintro s k C F x b ⟨G,i,n,corners,path,ie,pow⟩ sk pt free
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨y,by'⟩ := grp.reversible.onto b o
  have yb := an_swap w by'
  obtain ⟨j,ni⟩ := plus n i
  obtain ⟨N,nn⟩ := plus n n
  have closed := (bu_closed w (bv_forget w (bcu_pick corners)).1).2
  obtain ⟨H,new,rule⟩ := bcu_double w hA hB mask nh closed pt free.1 yb path
    (bcu_inside w corners).2 ie ni
  exact ⟨H,j,N,fun R start more =>
    more s k C F G H x b y (corners R start more) sk pt free yb rule,new,
    (rc_add_step w ie ni).mp nn,rpow_succ pow sk ((ri_double w two).mpr nn)⟩

/-- The empty corner is never removed from the projective count. -/
theorem bcu_loss_count (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (path : BCuList Q e o A B i G) (ie : IntrinsicSum Q i e n) :
    BVOutside Q e o (fun p => ∃ m c r N, am_mul Q e o p p m ∧
      CountRead Q e o (BVLeft Q e o A B p G) m c r ∧
      BUCount Q e o A B p N ∧ IntrinsicSum Q c n N) := by
  refine bv_map (bcu_loss w hA hB path) ?_
  intro p hp loss
  obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
  obtain ⟨R,⟨m,c,r,pp,read,ce⟩,ri⟩ := loss N grid
  exact ⟨m,c,r,N,pp,read,grid,az_rotate w ce (an_swap w ie) ri⟩

#print axioms bcu_count
#print axioms bcu_loss_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
