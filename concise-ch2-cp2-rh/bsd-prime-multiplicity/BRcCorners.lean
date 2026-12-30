import BRcWalk
import BRcGap
import BRcProduct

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
variable {E₀ : X → Prop}

/-- Every factor, including the ones introduced first, obeys the
    common exclusion chosen before constructing the product. -/
theorem brc_avoids (w : rw_marked Q e o f M D P)
    (prod : BRcProduct Q e o t j u) : BSpAvoid Q e o t u := by
  refine (prod (fun _ a => rc_count Q e o a ∧ BSpAvoid Q e o t a) ?_ ?_).2
  · intro _ _
    refine ⟨count_one w,?_⟩
    rintro p hp ⟨a,ha,pa⟩
    exact (hp.2.2.1 (factor_one w hp.1 ha pa).1).elim
  rintro _ _ _ _ _ ⟨ha,avoid⟩ _ hp pt pa
  exact ⟨count_mul w hp.1 ha pa,(bsp_avoid_mul w hp ha pa pt).mpr avoid⟩

/-- Use the same marked cells and the same prime entry in every
    repeated intersection. The two strides see different supports. -/
def BRcJoint (Q : X → X → Prop) (e o A B h i t q : X) (C : X → Prop) : Prop :=
  ∃ F R b l G, BCuCorners Q e o A B i C F R ∧ BCuList Q e o A B b R ∧
    IntrinsicSum Q b e l ∧ rpow_at Q e o q i l ∧ BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
    ∀ j g p, BRcProduct Q e o t j g → CountPrime Q e o p → CountDvd Q e o p g →
      BPySteps Q e o A B h p i C F G ∧ BCuGrid Q e o A B h l R p ∧
      (∀ a, BCuTrace Q e o A B l R p a ↔ BUCoeff Q e o A B h p a) ∧
      ∃ a, BCuTrace Q e o A B l R p a ∧ BUCoeff Q e o A B h p a ∧
        ∀ u v r m k I, rc_count Q e o u → am_mul Q e o p u v →
          am_mul Q e o p v r → am_mul Q e o p p m →
          BORepeat Q e o (BFsKeep Q o (CountDvd Q e o r) (BUCoeff Q e o A B h)) k I →
          ∃ H J, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) k H ∧
            BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) k J ∧
            ∀ n x, rc_count Q e o n → BOTotal Q e o I n x →
            ∃ y z c d, BKAt Q e o H n p y ∧ BKAt Q e o J n m z ∧
              am_mul Q e o a y c ∧ am_mul Q e o p z d ∧ IntrinsicSum Q x d c

/-- An actual chain can be recovered from these joint readings by
    testing even one prime. No independence claim is inferred solely
    from the number of corners. -/
theorem brc_corners (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (gap : BRcGap Q e o A B h d s t) (two : IntrinsicSum Q e e q) :
    BUChain Q e o A B i C ↔
      ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ BRcGap Q e o A B h d s r ∧
        BRcJoint Q e o A B h i r q C := by
  constructor
  · intro chain
    obtain ⟨F,pick⟩ := bv_pick chain
    obtain ⟨R,b,l,corners,marks,bl,pow⟩ := bcu_count w hA hB mask nh two pick
    obtain ⟨G,path,steps⟩ := bpy_steps w hA hB mask nh pick
    obtain ⟨r,hr,nr,all⟩ := bv_join w (bv_keep ht nt) (bv_join w steps (bcu_loss_count w hA hB marks bl))
    refine ⟨r,hr,nr,fun p hp pr => gap p hp (all p hp pr).1,F,R,b,l,G,corners,marks,bl,pow,path,?_⟩
    intro j g p prod hp pg
    obtain ⟨pt,run,m,c,y,N,pp,left,grid,cn⟩ := all p hp (brc_avoids w prod p hp pg)
    have keep := (gap p hp pt).1
    have data := (bu_reading w hA hB mask).1
    have hh := ((bu_mask w hA hB).2 h mask).1
    obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
    have trace : ∀ v, BCuTrace Q e o A B l R p v ↔ BUCoeff Q e o A B h p v :=
      fun _ => bcu_trace w hA hB hh hp keep pp left grid cn
    refine ⟨run,⟨keep,m,c,y,N,pp,left,grid,cn,bcu_balance w hA hB mask hp keep grid⟩,
      trace,a,(trace a).mpr pa,pa,?_⟩
    intro u v r m k I hu pu pv sq more
    obtain ⟨H,J,mid,out,rel⟩ := brc_walk w hA hB hh hp keep pa hu pu pv more
    have mdata := (bo_layer w (bfs_keep w data (bic_test w (count_mul w hp.1 hu pu))) mid).2
    have odata := (bo_layer w (bfs_keep w data (bic_test w hu)) out).2
    exact ⟨H,J,mid,out,fun _ _ hn obs => brc_total (F:=I) w mdata odata hp.1 hp.2.1
      (data.2.1 p a hp.1 hp.2.1 pa) rel sq hn obs⟩
  rintro ⟨r,hr,nr,_,F,R,b,l,G,_,_,_,_,_,all⟩
  obtain ⟨p,hp,pr,_⟩ := bce_prime w hr nr (count_one w)
  have one := (brc_power w hp pr (rpow_one w (cd_axis w hp.1))).2 (am_one_live w)
  have pp : CountDvd Q e o p p := ⟨e,count_one w,am_one_right w (cd_axis w hp.1)⟩
  exact (bv_forget w (bpy_chain w hA hB mask nh (all e p p one hp pp).1).1).1

#print axioms brc_avoids
#print axioms BRcJoint
#print axioms brc_corners
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
