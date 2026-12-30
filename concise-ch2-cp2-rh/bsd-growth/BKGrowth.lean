import BKBalance
import BKRoom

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

/-- One unconditional result about the two scan operations. It applies
    to every whole reading normalized at the unit. -/
def BKGrowth (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  (∀ n, rc_count Q e o n →
    (∀ m v, rc_count Q e o m → ¬ SameRow Q m o →
      BKAt Q e o F n m v → BKInterp Q e o F n m v) ∧
    (∃ u, BOTotal Q e o (BODiv Q e o F) n u) ∧
    (∃ v, BOScan Q e o (BKAt Q e o F n) o n v) ∧
    (∀ u v, BOTotal Q e o (BODiv Q e o F) n u →
      BOScan Q e o (BKAt Q e o F n) o n v → SameRow Q u v) ∧
    (∀ a d c t u v, rc_count Q e o a → rc_count Q e o d → Within Q e o d a →
      IntrinsicSum Q a d n → IntrinsicSum Q d e c → am_mul Q e o d c t →
      BOScan Q e o (BKAt Q e o F n) o a u → BOTotal Q e o (BODiv Q e o F) n v →
      ∃ z, rc_count Q e o z ∧ IntrinsicSum Q u z v ∧ IntrinsicSum Q z z t) ∧
    (BKUp Q e o F n → BKUp Q e o (BODiv Q e o F) n) ∧
    ∀ j G, BORepeat Q e o F j G → BKDown Q e o G n → BKDown Q e o F n) ∧
  (BOThin Q e o (BODiv Q e o F) ↔ BKBalance Q e o F) ∧
  (BOThin Q e o (BODiv Q e o F) → BKCancel Q e o F) ∧
  (BKCancel Q e o F → ∃ n, BKDown Q e o F n) ∧
  ((∀ n, rc_count Q e o n → BKUp Q e o F n) →
    ∀ j G, BORepeat Q e o F j G → ¬ BOThin Q e o (BODiv Q e o G))

theorem bk_growth (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) : BKGrowth Q e o F := by
  refine ⟨?_,bk_balance w data unit,bk_cancel w data unit,bk_sign w data,?_⟩
  · intro n hn
    exact ⟨fun _ _ hm nm => bk_interpolate w data hm nm hn,
      bo_exists w (bo_sum_data w (bo_repeat_data w data)) (rc_null am_refl) hn,
      bo_exists w (bk_at_data w data hn) (rc_null am_refl) hn,
      fun _ _ => bk_transfer w data hn,
      fun _ _ _ _ _ _ ha hd => bk_split w data unit hd ha,
      bk_pass w data,fun _ _ => bk_earlier w data⟩
  intro up j G path thin
  have next := (bo_layer w data path).2
  obtain ⟨n,neg⟩ := bk_sign w next (bk_cancel w next (bk_unit w unit path) thin)
  obtain ⟨_,_,_,hi,_,⟨a,ha,ia⟩,_⟩ := id neg
  exact bk_disjoint w (up n (count_add w hi ha ia)) (bk_earlier w data path neg)

/-- The open step, in terms of marks in a fixed proper subfamily
    and cancellation of the forced triangular count. -/
def BKQuestion (Q : X → X → Prop) (e o A B h : X) : Prop :=
  BOThin Q e o (BUCoeff Q e o A B h) ∧
    ∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →
      (BKMore Q e o A B j ↔ BKBalance Q e o G)

theorem bk_question (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) :
    BUClaim Q e o A B h ↔ BKQuestion Q e o A B h := by
  have law := bu_reading w hA hB mask
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  refine (bu_step w law).trans ?_
  constructor
  · rintro ⟨base,step⟩
    refine ⟨base,?_⟩
    intro j G path
    exact (bk_more w).symm.trans ((step j G path).symm.trans
      (bk_balance w (bo_layer w law.1 path).2 (bk_unit w one path)))
  rintro ⟨base,eq⟩
  refine ⟨base,?_⟩
  intro j G path
  exact (bk_balance w (bo_layer w law.1 path).2 (bk_unit w one path)).trans
    ((eq j G path).symm.trans (bk_more w).symm)

#print axioms BKGrowth
#print axioms bk_growth
#print axioms BKQuestion
#print axioms bk_question
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
