import BHqPoint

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

/-- Outside a single exception, before the depth is supplied, the
    candidate passes exactly when it is a new signed point.
    Neither membership nor freshness is assumed of the candidate. -/
theorem bhq_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (marks : BCuList Q e o A B s F)
    (hx : ZRational Q e o x) (hy : ZRational Q e o y) :
    BVOutside Q e o (fun p => ∀ i G d, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      IntrinsicSum Q s d i →
      (BHqAt Q e o A B d (BVInsert Q F x y) (BOTotal Q e o G) p ↔
        BUPoint Q e o A B x y ∧ BCuFresh Q F x y)) := by
  obtain ⟨k,sk⟩ := (an_group w).reversible.toProbeSum.total s e
  have old := bhq_list w hA hB mask nh marks sk
  have diff : ¬ SameRow Q s k := fun eq => am_one_live w
    ((an_group w).cancel sk ((rc_add_zero w am_refl).mpr eq) am_refl)
  rcases bsg_cases (x:=x) (y:=y) w marks with hit|fresh
  · refine bv_map old ?_
    intro p _ before i G d path sd
    constructor
    · rintro ⟨r,v,u,rest,jump,pd,rv⟩
      exact (diff ((before i G d path sd).mp
        ⟨r,v,u,(bsg_same_tally w marks hit).mp rest,jump,pd,rv⟩)).elim
    exact fun yes => (yes.2 x y hit am_refl am_refl).elim
  rcases bhq_point w hA hB hx hy with pt|⟨no,unchanged⟩
  · have after := bhq_list w hA hB mask nh (bcu_insert marks sk pt fresh) sk
    exact bv_map after (fun _ _ check i G d path sd =>
      ⟨fun _ => ⟨pt,fresh⟩,fun _ => (check i G d path sd).mpr am_refl⟩)
  refine bv_map (bv_join w old unchanged) ?_
  rintro p _ ⟨before,same⟩ i G d path sd
  constructor
  · rintro ⟨r,v,u,rest,jump,pd,rv⟩
    exact (diff ((before i G d path sd).mp
      ⟨r,v,u,(same F r).mp rest,jump,pd,rv⟩)).elim
  exact fun yes => (no yes.1).elim

/-- A fixed layer suffices. -/
theorem bhq_fit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (marks : BCuList Q e o A B s F) (sd : IntrinsicSum Q s d i)
    (hx : ZRational Q e o x) (hy : ZRational Q e o y) :
    BVOutside Q e o (BHqAt Q e o A B d (BVInsert Q F x y) (BOTotal Q e o G)) ↔
      BUPoint Q e o A B x y ∧ BCuFresh Q F x y := by
  have test := bhq_test w hA hB mask nh marks hx hy
  constructor
  · intro out
    obtain ⟨_,_,_,_,check,yes⟩ := bv_witness w (bv_join w test out)
    exact (check i G d path sd).mp yes
  exact fun yes => bv_map test (fun _ _ check => (check i G d path sd).mpr yes)

#print axioms bhq_test
#print axioms bhq_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
