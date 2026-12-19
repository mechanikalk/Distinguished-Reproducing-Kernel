import BranchAnswerCapacity

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Every record at the least possible depth has a distinct opposite
    record. The two correspond to different answers and the same
    paired table. This includes the first family with a single parent. -/
theorem branch_full_opposite (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let retains := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let loses := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∃ G, binary d R G ∧ ¬ sameOn d R F G ∧
        equal (cross (W F)) (W G) ∧ equal (across W F) (across W G)
    ∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
      ∀ R, SameViews Q R → ∀ W, retains d R W → fits d R b W →
        reflects d R W ∧ (∀ T, outputs d R W T ↔ level b Q T) ∧ loses d R W := by
  intro equal move stage level stable binary sameOn retains fits reflects outputs opposite cross
  intro paired across loses
  intro t n d b two power count R r W keep bound
  obtain ⟨read,full⟩ := (branch_answer_capacity w ee t n d b two power count R r W keep).2 bound
  refine ⟨read,full,?_⟩
  intro F f
  have hd := (branch_power_cancel w two power).1
  rcases rc_cases hd with zero|⟨p,hp,step⟩
  · exact ((branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) power).2 zero).elim
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨a,_,prior,_⟩ := rpow_total w ht hp
  obtain ⟨c,prod,_⟩ := am_total w ht a
  have aa := ad_right w (an_group w) two am_one_left am_one_left prod
  have cb := rpow_congr w (rpow_succ prior step prod) count am_refl am_refl
  have proj := branch_project w a c (branch_power_cancel w two prior).1 aa Q
  have move := branch_level_move w c b cb Q
  obtain ⟨live,parent⟩ := (proj _).mp ((move _).mpr (bound F f))
  obtain ⟨_,_,_,diff,rt⟩ := branch_crossing w ee back face sq miss _ live
  have other := (move _).mp ((branch_root_level w a c (branch_power_cancel w two prior).1
    aa Q _ _ rt).mpr parent)
  obtain ⟨G,g,eq⟩ := (full _).mpr other
  have flip : equal (cross (W F)) (W G) := fun i j => (eq i j).symm
  have vg := branch_last Q e o b Q _ (bound G g)
  have pair := ((branch_paired_reading w ee back face sq miss _ live).2.2.2 _ vg).2.2
  exact ⟨G,g,fun same => diff (fun i j => ((read F G f g).mpr same i j).trans (eq i j)),
    flip,pair.mpr (.inr flip)⟩

#print axioms branch_full_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
