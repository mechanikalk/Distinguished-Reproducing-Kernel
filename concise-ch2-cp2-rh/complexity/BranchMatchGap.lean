import BranchMatchOffer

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

/-- For every polynomial schedule a legal one-question
    verification occurs at a level where no offered height can
    suffice for deciding or producing the required answer. -/
theorem branch_match_gap (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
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
    let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
    let contactSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (injects (contactRecords d R)) r
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let matchTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        P (fun _ => SameRow Q) → P (fun _ => Contact.A Q) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let matchTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m W i j, IntrinsicSum Q d d m ∧ matchTerm m R W ∧
        ∀ F, binary d R F → (W (siblings F) i j ↔ B F)
    let matchCheck := fun d R m S V h => verification (oneSource d R) (matchTests d R) h m S V
    let matchMake := fun d R m S V h => construction (oneSource d R) (matchTests d R) h m S V
    let matchDecide := fun d R m S V h => decision (oneSource d R) (matchTests d R) h m S V
    ∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R → ∀ B,
      generated (computed (contactSize t R)) B →
      ∃ n d V, rpow_at Q e o t n d ∧ legal d R d R V ∧ matchCheck d R d R V e ∧
        ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h →
          ¬ matchMake d R d R V k ∧ ¬ matchDecide d R d R V k := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro blank named contact appears oneSource room oneBudget combinedBudget generated injects
  intro width baseBudget productBudget underBudget computed raw flip inquiries agreeable delivers
  intro markedBit candidate verification construction decision contactRecords contactSize siblings matchTerm matchTests
  intro matchCheck matchMake matchDecide
  let portion := fun b S (F : (X → X → Prop) → Prop) U => level b S U ∧ F U
  intro t two R r B gen
  obtain ⟨large,raise⟩ := branch_match_offer w _ B gen
  obtain ⟨n,d,u,_,power,hu,ud,_,_,_,_,fail⟩ :=
    branch_inquiry_gap w ee back face sq miss turn t two R r _ large
  have small (k h : X) (hk : rc_count Q e o k) (hh : rc_count Q e o h) (o' : B n k h) :
      ∃ a m, IntrinsicSum Q k e a ∧ IntrinsicSum Q a a m ∧ rc_count Q e o m ∧ ro_less Q e o m u := by
    obtain ⟨a,m,z,ka,aa,hm,hz,offer⟩ := raise n k h hk hh o'
    exact ⟨a,m,ka,aa,hm,(fail m z hm hz offer).1⟩
  rcases branch_row_cases w n o with zero|live
  · have hd := (branch_count w two power).1
    obtain ⟨ok,check⟩ := branch_match_check w ee face sq miss turn d hd R d R hd r (fun _ x => x)
    refine ⟨n,d,portion d R,power,ok,check,?_⟩
    intro k h hk hh offer
    obtain ⟨_,m,_,_,hm,lt⟩ := small k h hk hh offer
    have de := rpow_congr w power (rpow_zero (an_sum_axis w am_unit am_unit two)) am_refl zero
    have uo := rc_injective w ud (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1) de
    exact ((branch_bounds w m hm).1.2 (ro_lt_rows w lt am_refl uo)).elim
  obtain ⟨b,j,p,S,_,_,twice,hp,step,_,_,_,ok,check,law⟩ :=
    (branch_match_law w ee back face sq miss turn t n d two power R r).2 live
  refine ⟨n,d,portion b S,power,ok,check,?_⟩
  intro k h hk hh offer
  obtain ⟨a,m,ka,aa,_,lt⟩ := small k h hk hh offer
  have low := branch_match_double w k a m p b d hk ka aa hp step twice (ro_trans w lt (roc_next w ud))
  exact ⟨fun make => (law k hk).2.mp make low,
    fun decide => (law k hk).1.mp decide (ro_trans w low (roc_next w step))⟩

#print axioms branch_match_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
