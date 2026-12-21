import BranchReachFamilies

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

/-- Even unrestricted access through half the height leaves too many
    parts. A bound covering both factors would also cover the entire level
    after multiplying the allowance by itself. -/
theorem branch_reach_half (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let room := fun (B : X → X → Prop) i j =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
        ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
    let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
    let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
    let generated := fun (L : (X → X → X → Prop) → Prop) B =>
      ∀ P : (X → X → X → Prop) → Prop, P oneBudget → (∀ A, L A → P A) →
        (∀ A C, P A → P C → P (combinedBudget A C)) → P B
    let injects := fun (T : (X → X → Prop) → Prop) b =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        (∀ A, T A → level b Q (get A)) ∧
        ∀ A B, T A → T B → (equal (get A) (get B) ↔ equal A B)
    let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
      ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
    let baseBudget := fun (size : X → X → Prop) n k h => size n k ∧ SameRow Q k h
    let productBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ am_mul Q e o i a k ∧ am_mul Q e o j b h
    let underBudget := fun (A C : X → X → X → Prop) =>
      ∀ n k h, rc_count Q e o n → rc_count Q e o k → rc_count Q e o h → C n k h → room (A n) k h
    let computed := fun size B => ∀ P : (X → X → X → Prop) → Prop,
      P oneBudget → P (baseBudget size) →
      (∀ A C, P A → P C → P (combinedBudget A C)) →
      (∀ A C, P A → P C → P (productBudget A C)) →
      (∀ A C, P A → underBudget A C → P C) → P B
    let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
    let contactSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (injects (contactRecords d R)) r
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let allowedStage := fun t (C : X → X → Prop) d h =>
      (SameRow Q h o ∨ C d h) ∧ ∀ n, rpow_at Q e o t n d → within n h
    let stageRoom := fun t C L =>
      ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d →
        ∃ k u j q h b, rc_count Q e o k ∧ rc_count Q e o u ∧ B n k u ∧
          allowedStage t C d h ∧ rpow_at Q e o t j q ∧ rpow_at Q e o t h b ∧
          IntrinsicSum Q j h n ∧ ¬ ro_less Q e o k q
    let firstHalf := fun t d h => ∀ n j, rpow_at Q e o t n d → rc_count Q e o j →
      IntrinsicSum Q j h n → ¬ ro_less Q e o j h
    ∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
      ¬ stageRoom t (firstHalf t) (computed (contactSize t R)) := by
  intro equal move stage level room oneBudget combinedBudget generated injects width
  intro baseBudget productBudget underBudget computed contactRecords contactSize within allowedStage stageRoom firstHalf
  let tower := fun t i n => ∃ x, rpow_at Q e o t i x ∧ rpow_at Q e o t x n
  let bounded := fun t (B : X → X → X → Prop) r => rc_count Q e o r ∧
      ∀ i n j y, tower t i n → IntrinsicSum Q i r j → tower t j y →
        ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h → within y k ∧ within y h
  rintro t two R r ⟨B,gen,all⟩
  have parent := branch_inquiry_polynomial w ee back face sq miss turn t two R r B gen
  obtain ⟨a,prior⟩ := branch_scale_bound w ee t two R r B parent
  let D := fun n x y => ∃ k u, rc_count Q e o k ∧ rc_count Q e o u ∧ B n k u ∧
    within k x ∧ within k y
  have small : bounded t D a := by
    refine ⟨prior.1,?_⟩
    rintro i n j y start step finish x z _ _ ⟨k,u,hk,hu,offer,left,right⟩
    have cap := (prior.2 i n j y start step finish k u hk hu offer).1.2
    exact ⟨branch_scale_widen w x k y left hk cap,branch_scale_widen w z k y right hk cap⟩
  obtain ⟨p,_,prod⟩ := branch_scale_combine w t D D a a two small small
  obtain ⟨n,hn,gap⟩ := branch_scale_gap w t _ p two prod
  obtain ⟨d,_,power,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hn
  obtain ⟨m,hm,step⟩ := branch_inquiry_predecessor w t n d two power
  obtain ⟨k,u,j,q,h,b,hk,hu,offer,cut,jq,hb,sum,room⟩ := all n d power
  have half : ¬ ro_less Q e o j h := by
    rcases cut.1 with zero|law
    · exact fun lt => (branch_bounds w j (rpow_count jq)).1.2 (ro_lt_rows w lt am_refl zero)
    exact law n j power (rpow_count jq) sum
  have hq := (branch_count w two jq).1
  have below : within q b :=
    ⟨(branch_count w two hb).1,fun lt => half ((branch_depth_order w t j q h b two jq hb).mpr lt)⟩
  have both := branch_scale_widen w b q k below hq room
  have left : D n q q := ⟨k,u,hk,hu,offer,⟨hq,room⟩,hq,room⟩
  have right : D n b b := ⟨k,u,hk,hu,offer,both,both⟩
  have mult := (rpow_add_iff w jq hb sum).mp power
  have hd := rc_succ hm step
  have low := (gap d m power hm step d d hd hd
    ⟨q,q,b,b,hq,hq,both.1,both.1,left,right,mult,mult⟩).1
  exact ro_reverse w low (roc_next w step)

#print axioms branch_reach_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
