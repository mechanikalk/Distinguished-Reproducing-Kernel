import BWsReturn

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

/-- Read the second difference of the supplied table and count the
    remaining cells. The offset d is the depth minus the old list size. -/
def BHqAt (Q : X → X → Prop) (e o A B d : X) (F T : X → X → Prop) (p : X) : Prop :=
  ∃ R v u, BVTally Q e o A B p F R ∧ BGdJump Q e o T p v ∧
    IntrinsicSum Q p d u ∧ IntrinsicSum Q R v u

/-- This equivalence is local. The actual loss l need not be a
    successor and the marks H need not be points of the curve. -/
theorem bhq_calibrate (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (sd : IntrinsicSum Q s d i) (sk : IntrinsicSum Q s e k)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (grid : BUCount Q e o A B p N) (rest : BVTally Q e o A B p H r)
    (loss : IntrinsicSum Q r l N) :
    BHqAt Q e o A B d H (BOTotal Q e o G) p ↔ SameRow Q l k := by
  have layer := (bu_reading w hA hB mask).2.2.2 i G path
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,pv⟩ := layer.1.1 p hp.1 hp.2.1
  obtain ⟨t,ep⟩ := plus e p
  obtain ⟨z,ti⟩ := plus t i
  obtain ⟨b,pi⟩ := plus p i
  obtain ⟨u,pd⟩ := plus p d
  have us := defect_assoc w pd (an_swap w sd) pi
  have uk := az_rotate w us sk (an_swap w (az_rotate w ep pi ti))
  have fit := bv_balance w loss (layer.2.2.1 p N t z v hp keep grid ep ti pv) uk
  constructor
  · rintro ⟨a,x,y,read,jump,py,ax⟩
    exact fit.mp ((ag_rows w (bv_single w read rest) (am_rev ((bgd_jump w layer.1 hp pv).mp jump))
      ((an_group w).single py pd)).mp ax)
  intro lk
  exact ⟨r,v,u,rest,(bgd_jump w layer.1 hp pv).mpr am_refl,pd,fit.mpr lk⟩

/-- Use the same list at every prime outside one finite exclusion. -/
theorem bhq_list (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (marks : BCuList Q e o A B l H) (sk : IntrinsicSum Q s e k) :
    BVOutside Q e o (fun p => ∀ i G d, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      IntrinsicSum Q s d i →
      (BHqAt Q e o A B d H (BOTotal Q e o G) p ↔ SameRow Q l k)) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine bv_map (bv_join w (bv_keep hh nh) (bcu_loss w hA hB marks)) ?_
  rintro p hp ⟨keep,loss⟩ i G d path sd
  obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
  obtain ⟨r,rest,rl⟩ := loss N grid
  exact bhq_calibrate w hA hB mask path sd sk hp keep grid rest rl

#print axioms BHqAt
#print axioms bhq_calibrate
#print axioms bhq_list
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
