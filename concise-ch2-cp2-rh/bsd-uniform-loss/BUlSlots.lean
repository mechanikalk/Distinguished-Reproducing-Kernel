import BUlDigit
import BUlLive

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

/-- Every complete prime block has a live image. The square at
    depth zero and cube at positive depth reflect the lengths of
    the two intervals in which all entries cannot vanish. -/
def BUlSlots (Q : X → X → Prop) (e o h q : X) (G : X → X → Prop) : Prop :=
  ∀ p j n, CountPrime Q e o p → ¬ CountDvd Q e o p h → ¬ SameRow Q j o →
    rpow_at Q e o p j n → ∃ k m x, rpow_at Q e o p k m ∧
      BUlRoot Q e o q n m ∧ G m x ∧ ¬ SameRow Q x o

theorem bul_two (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (two : IntrinsicSum Q e e q) : BUlSlots Q e o h q (BUCoeff Q e o A B h) := by
  have data := (bu_reading w hA hB mask).1
  have hq := rc_succ (count_one w) two
  intro p j n hp keep nj pn
  obtain ⟨i,hi,ij⟩ := (rc_cases (rpow_count pn)).resolve_left nj
  obtain ⟨l,hl,qi⟩ := cd_mul w hq hi
  obtain ⟨u,_,qj⟩ := cd_mul w hq (rpow_count pn)
  have lu := ag_distrib w ij qi (am_one_right w (cd_axis w hq)) qj
  obtain ⟨k,lk⟩ := (an_group w).reversible.toProbeSum.total l e
  have ku := (rc_add_step w two lk).mp lu
  obtain ⟨a,pa,ha⟩ := bmo_pow w hp.1 (rc_succ hl lk)
  obtain ⟨b,hb,ab⟩ := cd_mul w hp.1 ha
  have pb := rpow_succ pa ku ab
  obtain ⟨x,ax⟩ := data.1 a ha (bmo_live w hp.2.1 pa)
  rcases hs_row_cases w x o with xo|nx
  · obtain ⟨y,by'⟩ := data.1 b hb (bmo_live w hp.2.1 pb)
    exact ⟨u,b,y,pb,bul_digit w hp hq ij pn qi qj pb ⟨q,hq,ri_two_live w two,lu⟩
      (bo_inside w),by',bul_double w hA hB mask hp keep pa ab ax by' xo⟩
  exact ⟨k,a,x,pa,bul_digit w hp hq ij pn qi qj pa ⟨e,count_one w,am_one_live w,lk⟩
    ⟨e,count_one w,ku⟩,ax,nx⟩

theorem bul_three (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ni : ¬ SameRow Q i o)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e q) :
    BUlSlots Q e o h q G := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have hr := rc_succ (count_one w) two
  have hq := rc_succ hr three
  intro p j n hp keep nj pn
  obtain ⟨s,hs,sj⟩ := (rc_cases (rpow_count pn)).resolve_left nj
  obtain ⟨l,hl,qs⟩ := cd_mul w hq hs
  obtain ⟨u,_,qj⟩ := cd_mul w hq (rpow_count pn)
  have lu := ag_distrib w sj qs (am_one_right w (cd_axis w hq)) qj
  obtain ⟨k,lk⟩ := (an_group w).reversible.toProbeSum.total l e
  obtain ⟨t,lt⟩ := (an_group w).reversible.toProbeSum.total l r
  have kt := (rc_add_step w two lk).mp lt
  have tu := (rc_add_step w three lt).mp lu
  obtain ⟨a,pa,ha⟩ := bmo_pow w hp.1 (rc_succ hl lk)
  obtain ⟨b,hb,ab⟩ := cd_mul w hp.1 ha
  have pb := rpow_succ pa kt ab
  obtain ⟨x,ax⟩ := data.1 a ha (bmo_live w hp.2.1 pa)
  rcases hs_row_cases w x o with xo|nx
  · obtain ⟨y,by'⟩ := data.1 b hb (bmo_live w hp.2.1 pb)
    rcases hs_row_cases w y o with yo|ny
    · obtain ⟨c,hc,bc⟩ := cd_mul w hp.1 hb
      have pc := rpow_succ pb tu bc
      obtain ⟨z,cz⟩ := data.1 c hc (bmo_live w hp.2.1 pc)
      exact ⟨u,c,z,pc,bul_digit w hp hq sj pn qs qj pc ⟨q,hq,roc_live w hr three,lu⟩
        (bo_inside w),cz,bul_triple w hA hB mask path ni hp keep pa ab bc ax by' cz xo yo⟩
    exact ⟨t,b,y,pb,bul_digit w hp hq sj pn qs qj pb ⟨r,hr,ri_two_live w two,lt⟩
      ⟨e,count_one w,tu⟩,by',ny⟩
  exact ⟨k,a,x,pa,bul_digit w hp hq sj pn qs qj pa ⟨e,count_one w,am_one_live w,lk⟩
    ⟨r,hr,(rc_add_step w two kt).mpr tu⟩,ax,nx⟩

#print axioms BUlSlots
#print axioms bul_two
#print axioms bul_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
