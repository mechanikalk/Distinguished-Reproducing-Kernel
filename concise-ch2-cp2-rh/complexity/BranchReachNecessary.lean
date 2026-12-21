import BranchReachUnit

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

/-- On every family, passing from checks to construction, checks to
    decisions, or construction to checks requires room for the remaining parts. -/
theorem branch_reach_necessary (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let passesTo := fun t L H K => ∀ P, atScale t L P H → atScale t L P K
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
    let unitStage := fun t C (_ d : X) (U : X → X → Prop) (_ m : X) (S : X → X → Prop) V => usingStage t C stagedCheck d U m S V e
    ∀ t, IntrinsicSum Q e e t → ∀ C L,
      (atScale t L (unitStage t C) (usingStage t C stagedMake) → stageRoom t C L) ∧
      (atScale t L (unitStage t C) (usingStage t C stagedDecide) → stageRoom t C L) ∧
      (passesTo t L (usingStage t C stagedMake) (usingStage t C stagedCheck) → stageRoom t C L) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro blank named contact appears oneSource oneBudget combinedBudget generated works byDepth
  intro raw inquiries agreeable delivers markedBit candidate verification construction decision atScale
  intro passesTo gate siblings bothChildren twinSteps twinReading within throughStage stagedCheck stagedMake
  intro stagedDecide allowedStage usingStage stageRoom unitStage
  let identityTask := fun (F : (X → X → Prop) → Prop) => F
  intro t two C L
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  have r := views_self Q
  have single (n d : X) (power : rpow_at Q e o t n d) :
      legal d Q d Q identityTask ∧ usingStage t C stagedCheck d Q d Q identityTask e := by
    obtain ⟨ok,check⟩ := branch_reach_check w ee back face sq miss turn t n d two power Q r o (rc_null am_refl)
    exact ⟨ok,o,(branch_reach_cut w t n d two power C).1,check⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨B,gen,all⟩
    have use : generated L (combinedBudget B oneBudget) :=
      fun P unit start plus => plus B oneBudget (gen P unit start plus) unit
    refine ⟨_,use,?_⟩
    intro n d power
    obtain ⟨ok,check⟩ := single n d power
    obtain ⟨k,u,hk,hu,offer,h,cut,make⟩ := all n d power Q r n d power Q r _ ok check
    obtain ⟨j,q,b,jq,hb,sum⟩ := (branch_reach_cut w t n d two power C).2.2 h cut
    obtain ⟨i,ki⟩ := (an_group w).reversible.toProbeSum.total k e
    obtain ⟨v,uv⟩ := (an_group w).reversible.toProbeSum.total u e
    obtain ⟨z,hq⟩ := (an_group w).reversible.toProbeSum.total h q
    have hi := rc_succ hk ki
    have hh := rpow_count hb
    have record := branch_reach_extra w ee back face sq miss turn t n d two power Q r h k i hh hk ki make
    have bound := branch_reach_lower w ee back face sq miss turn t n d two power Q r
      j q h b jq hb sum i hi record z hq
    have hq' := (branch_count w two jq).1
    have room := branch_lower w hq' hh (an_swap w hq)
    exact ⟨i,v,j,q,h,b,hi,rc_succ hu uv,⟨k,u,e,e,hk,hu,he,he,offer,⟨am_refl,am_refl⟩,ki,uv⟩,
      cut,jq,hb,sum,(branch_scale_widen w q z i ⟨hq',room⟩ (branch_add w hh hq' hq) bound).2⟩
  · rintro ⟨B,gen,all⟩
    refine ⟨B,gen,?_⟩
    intro n d power
    obtain ⟨ok,check⟩ := single n d power
    obtain ⟨k,u,hk,hu,offer,h,cut,decision⟩ := all n d power Q r n d power Q r _ ok check
    obtain ⟨j,q,b,jq,hb,sum⟩ := (branch_reach_cut w t n d two power C).2.2 h cut
    exact ⟨k,u,j,q,h,b,hk,hu,offer,cut,jq,hb,sum,
      branch_reach_need w ee back face sq miss turn t n d two power Q r j q h b jq hb sum k hk decision⟩
  intro pass
  obtain ⟨B,gen,all⟩ := branch_inquiry_unit w t L _ _ pass
  refine ⟨B,gen,?_⟩
  intro n d power
  obtain ⟨A,U,_,u,diff,ok,make,_⟩ := branch_inquiry_extra w ee back face sq miss turn t n d two power Q r
  obtain ⟨k,v,hk,hv,offer,h,cut,check⟩ := all n d power Q r e t
    (rpow_one w (an_sum_axis w am_unit am_unit two)) Q r _ ok
    ⟨o,(branch_reach_cut w t n d two power C).1,make _ _ e he⟩
  obtain ⟨j,q,b,jq,hb,sum⟩ := (branch_reach_cut w t n d two power C).2.2 h cut
  exact ⟨k,v,j,q,h,b,hk,hv,offer,cut,jq,hb,sum,
    branch_reach_dual w ee back face sq miss turn t n d two power Q r j q h b jq hb sum A U diff u k hk check⟩

#print axioms branch_reach_necessary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
