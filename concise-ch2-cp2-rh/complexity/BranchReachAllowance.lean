import BranchReachNecessary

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

/-- Combining a bound for the remaining parts with the recovered
    width of the input supplies one allowance for all three tasks. -/
theorem branch_reach_allowance (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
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
    let works := fun t (P : X → X → (X → X → Prop) → X → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → Prop)
        (test : X → (X → X → Prop) → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → (X → X → Prop) → Prop)
        (B : X → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
        P n d R a m S V → test d R m S V (B n)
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
    let byDepth := fun (H : X → (X → X → Prop) → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → X → Prop)
        d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ H d R m S V k
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let delivers := fun C J h L => ∃ V, inquiries C J h V ∧ ∀ F, C F → agreeable L F (V F)
    let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
      U e e ↔ B F
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    let verification := fun C J h m S
        (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
      ∀ T, level m S T → delivers C J h (markedBit (fun F => V F T))
    let construction := fun C J h m S V => delivers C J h (candidate m S V)
    let decision := fun C J h m S V => delivers C J h (markedBit (fun F => finds m S (V F)))
    let atScale := fun t L P H => ∃ B, generated L B ∧ works t P (byDepth H) B
    let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
    let contactSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (injects (contactRecords d R)) r
    let gate := fun i j => Q i j ∨ Links K i j
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    let twinReading := fun d R i (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m J x y, IntrinsicSum Q d d m ∧ twinSteps i J ∧
        ∀ F, oneSource d R F → (J (bothChildren m R F) x y ↔ B F)
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let throughStage := fun d R h B => ∃ i, within h i ∧ twinReading d R i B
    let stagedCheck := fun h d R m S V k => verification (oneSource d R) (throughStage d R h) k m S V
    let stagedMake := fun h d R m S V k => construction (oneSource d R) (throughStage d R h) k m S V
    let stagedDecide := fun h d R m S V k => decision (oneSource d R) (throughStage d R h) k m S V
    let allowedStage := fun t (C : X → X → Prop) d h =>
      (SameRow Q h o ∨ C d h) ∧ ∀ n, rpow_at Q e o t n d → within n h
    let usingStage := fun t C (H : X → X → (X → X → Prop) → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → X → Prop) d R m S V k =>
      ∃ h, allowedStage t C d h ∧ H h d R m S V k
    let stageRoom := fun t C L =>
      ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d →
        ∃ k u j q h b, rc_count Q e o k ∧ rc_count Q e o u ∧ B n k u ∧
          allowedStage t C d h ∧ rpow_at Q e o t j q ∧ rpow_at Q e o t h b ∧
          IntrinsicSum Q j h n ∧ ¬ ro_less Q e o k q
    ∀ t, IntrinsicSum Q e e t → ∀ C R, SameViews Q R →
      stageRoom t C (computed (contactSize t R)) →
      ∀ P, atScale t (computed (contactSize t R)) P (usingStage t C stagedCheck) ∧
        atScale t (computed (contactSize t R)) P (usingStage t C stagedMake) ∧
        atScale t (computed (contactSize t R)) P (usingStage t C stagedDecide) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro blank named contact appears oneSource room oneBudget combinedBudget generated works
  intro injects width baseBudget productBudget underBudget computed byDepth raw inquiries agreeable
  intro delivers markedBit candidate verification construction decision atScale contactRecords contactSize gate
  intro siblings bothChildren twinSteps twinReading within throughStage stagedCheck stagedMake stagedDecide allowedStage
  intro usingStage stageRoom
  let tasks := fun t d R
        (P : X → (X → X → Prop) → (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop) =>
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V → P m S V
  let stageCost := fun d R h k L => delivers (oneSource d R) (throughStage d R h) k L
  rintro t two C R r ⟨B,gen,room⟩ P
  let size := contactSize t R
  let D := combinedBudget B (baseBudget size)
  have build : generated (computed size) D := fun A one start plus =>
    plus B _ (gen A one start plus) (start _ (fun _ _ given _ _ _ => given))
  have all (n d : X) (power : rpow_at Q e o t n d) :
      ∃ z v h, rc_count Q e o z ∧ rc_count Q e o v ∧ D n z v ∧ allowedStage t C d h ∧
        ∀ U, SameViews Q U → tasks t d U (fun m S V =>
          stagedCheck h d U m S V z ∧ stagedMake h d U m S V z ∧ stagedDecide h d U m S V z) := by
    obtain ⟨k,u,j,q,h,b,hk,hu,offer,cut,jq,hb,sum,cap⟩ := room n d power
    obtain ⟨l,step⟩ := (an_group w).reversible.toProbeSum.total n e
    obtain ⟨z,kz⟩ := (an_group w).reversible.toProbeSum.total k l
    obtain ⟨v,uv⟩ := (an_group w).reversible.toProbeSum.total u l
    obtain ⟨i,total⟩ := (an_group w).reversible.toProbeSum.total h q
    obtain ⟨a,ka⟩ := (an_group w).reversible.toProbeSum.total h k
    have hn := rpow_count power
    have hl := rc_succ hn step
    have hh := rpow_count hb
    have hq := (branch_count w two jq).1
    have hi := branch_add w hh hq total
    have ha := branch_add w hh hk ka
    have hz := branch_add w hk hl kz
    have le : ¬ ro_less Q e o a i :=
      fun low => cap ((branch_prefix_order w h q k i a hh hq hk total ka).mpr low)
    have upper : ¬ ro_less Q e o z a := by
      intro low
      have below := (branch_prefix_order w k h l a z hk hh hl (an_swap w ka) kz).mpr low
      exact (cut.2 n power).2 (ro_trans w (roc_next w step) below)
    have bound := (branch_scale_widen w i a z ⟨hi,le⟩ ha upper).2
    have measure := (branch_inquiry_size w ee back face sq miss turn t n d l two power step R r l).mpr am_refl
    refine ⟨z,v,h,hz,branch_add w hu hl uv,⟨k,u,l,l,hk,hu,hl,hl,offer,⟨measure,am_refl⟩,kz,uv⟩,cut,?_⟩
    intro U live x m count S s V ok
    have pad (L) (cost : stageCost d U h i L) : stageCost d U h z L := by
      obtain ⟨W,path,read⟩ := cost
      exact ⟨W,branch_reach_pad w _ _ i z hi hz bound W path,read⟩
    obtain ⟨check,make,decision⟩ := branch_reach_tasks w ee back face sq miss turn t n d two power
      U live j q h b jq hb sum i total x m count S s V ok
    exact ⟨fun T a => pad _ (check T a),pad _ make,pad _ decision⟩
  refine ⟨⟨D,build,?_⟩,⟨D,build,?_⟩,⟨D,build,?_⟩⟩
  · intro n d power U u a m count S s V ok _
    obtain ⟨z,v,h,hz,hv,offer,cut,good⟩ := all n d power
    exact ⟨z,v,hz,hv,offer,h,cut,(good U u a m count S s V ok).1⟩
  · intro n d power U u a m count S s V ok _
    obtain ⟨z,v,h,hz,hv,offer,cut,good⟩ := all n d power
    exact ⟨z,v,hz,hv,offer,h,cut,(good U u a m count S s V ok).2.1⟩
  intro n d power U u a m count S s V ok _
  obtain ⟨z,v,h,hz,hv,offer,cut,good⟩ := all n d power
  exact ⟨z,v,hz,hv,offer,h,cut,(good U u a m count S s V ok).2.2⟩

#print axioms branch_reach_allowance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
