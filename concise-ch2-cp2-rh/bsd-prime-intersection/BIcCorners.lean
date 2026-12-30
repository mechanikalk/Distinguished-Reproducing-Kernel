import BIcLayer
import BIcPrime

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

/-- Every factor, including the ones introduced first, obeys the
    common exclusion chosen before constructing the product. -/
theorem bic_avoids (w : rw_marked Q e o f M D P)
    (prod : BIcProduct Q e o t j u) : BSpAvoid Q e o t u := by
  refine (prod (fun _ a => rc_count Q e o a ∧ BSpAvoid Q e o t a) ?_ ?_).2
  · intro _ _
    refine ⟨count_one w,?_⟩
    rintro p hp ⟨a,ha,pa⟩
    exact (hp.2.2.1 (factor_one w hp.1 ha pa).1).elim
  rintro _ _ _ _ _ ⟨ha,avoid⟩ _ hp pt _ pa
  exact ⟨count_mul w hp.1 ha pa,(bsp_avoid_mul w hp ha pa pt).mpr avoid⟩

/-- Read the prime multiplier from the cells outside the actual
    selection cube. A single value works in every intersection,
    at every depth, with the square correction still present. -/
def BIcJoint (Q : X → X → Prop) (e o A B h i t q : X) (C : X → Prop) (F : X → X → Prop) : Prop :=
  ∃ R b l G, BCuCorners Q e o A B i C F R ∧ BCuList Q e o A B b R ∧
    IntrinsicSum Q b e l ∧ rpow_at Q e o q i l ∧ BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
    ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      BPySteps Q e o A B h p i C F G ∧ BCuGrid Q e o A B h l R p ∧
      (∀ a, BCuTrace Q e o A B l R p a ↔ BUCoeff Q e o A B h p a) ∧
      ∃ a, BCuTrace Q e o A B l R p a ∧ BUCoeff Q e o A B h p a ∧
        ∀ m u v j H I n x z, am_mul Q e o p p m → rc_count Q e o u →
          ¬ CountDvd Q e o p u → am_mul Q e o p u v →
          BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) j H →
          BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) j I →
          rc_count Q e o n → ¬ SameRow Q n o → BOTotal Q e o H n x → BOTotal Q e o I n z →
          ∃ y g r s, BKAt Q e o H n p y ∧ BKAt Q e o H n m g ∧
            am_mul Q e o a y r ∧ am_mul Q e o p g s ∧ IntrinsicSum Q z s r

theorem bic_corners (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (gap : BMvGap Q e o A B h d s t) (two : IntrinsicSum Q e e q) :
    BVPick Q e o A B i C F ↔
      ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ BMvGap Q e o A B h d s r ∧
        BIcJoint Q e o A B h i r q C F := by
  constructor
  · intro pick
    obtain ⟨R,b,l,corners,marks,bl,pow⟩ := bcu_count w hA hB mask nh two pick
    obtain ⟨G,path,steps⟩ := bpy_steps w hA hB mask nh pick
    obtain ⟨r,hr,nr,all⟩ := bv_join w (bv_keep ht nt) (bv_join w steps (bcu_loss_count w hA hB marks bl))
    refine ⟨r,hr,nr,fun p hp pr => gap p hp (all p hp pr).1,R,b,l,G,corners,marks,bl,pow,path,?_⟩
    intro p hp pr
    obtain ⟨pt,run,m,c,y,N,pp,left,grid,cn⟩ := all p hp pr
    have keep := (gap p hp pt).1
    have data := (bu_reading w hA hB mask).1
    have hh := ((bu_mask w hA hB).2 h mask).1
    obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
    have trace : ∀ v, BCuTrace Q e o A B l R p v ↔ BUCoeff Q e o A B h p v :=
      fun _ => bcu_trace w hA hB hh hp keep pp left grid cn
    refine ⟨run,⟨keep,m,c,y,N,pp,left,grid,cn,bcu_balance w hA hB mask hp keep grid⟩,
      trace,a,(trace a).mpr pa,pa,?_⟩
    intro m u v j H I n x z sq hu fresh pu old more hn nn orig read
    obtain ⟨W,src,cut,rel,add⟩ := bic_layer w hA hB hh hu hp fresh keep pu pa old more
    obtain ⟨Y,other⟩ := (bo_sum_data w (bo_sum_data w cut)).1 n hn nn
    exact bsx_change w src cut hp (data.2.1 p a hp.1 hp.2.1 pa) rel sq hn nn orig other
      (add n x Y z hn orig other read)
  rintro ⟨r,hr,nr,_,_,_,_,_,_,_,_,_,_,all⟩
  obtain ⟨p,_,hp,_,pr⟩ := bv_witness w (bv_keep hr nr)
  exact (bpy_chain w hA hB mask nh (all p hp pr).1).1

#print axioms bic_avoids
#print axioms BIcJoint
#print axioms bic_corners
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
