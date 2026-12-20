import BranchMatchDecide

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

/-- For either half of the actual first split, checking,
    deciding and constructing use the same unaltered input.
    The origins settle unrestricted presence at one observation. -/
theorem branch_match_law (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let identityTask := fun (F : (X → X → Prop) → Prop) => F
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
    let portion := fun b S (F : (X → X → Prop) → Prop) U => level b S U ∧ F U
    let matchCheck := fun d R m S V h => verification (oneSource d R) (matchTests d R) h m S V
    let matchMake := fun d R m S V h => construction (oneSource d R) (matchTests d R) h m S V
    let matchDecide := fun d R m S V h => decision (oneSource d R) (matchTests d R) h m S V
    let halves := fun d R b S T => ∀ A, (level d R A ↔ level b S A ∨ level b T A) ∧
      ¬ (level b S A ∧ level b T A)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        matchDecide d R d R identityTask e ∧
        (¬ SameRow Q n o → ∃ b j p S T, rpow_at Q e o t j b ∧ IntrinsicSum Q b b d ∧
          rc_count Q e o p ∧ IntrinsicSum Q p e b ∧ SameViews Q S ∧ SameViews Q T ∧
          halves d R b S T ∧ legal d R d R (portion b S) ∧ matchCheck d R d R (portion b S) e ∧
          ∀ h, rc_count Q e o h →
            (matchDecide d R d R (portion b S) h ↔ ¬ ro_less Q e o h b) ∧
            (matchMake d R d R (portion b S) h ↔ ¬ ro_less Q e o h p)) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro blank named contact appears oneSource raw flip inquiries agreeable delivers
  intro markedBit candidate verification construction decision identityTask siblings matchTerm matchTests portion
  intro matchCheck matchMake matchDecide halves
  intro t n d two power R r
  refine ⟨branch_match_unit w ee _ _ _
    (branch_match_presence w ee back face sq miss turn t n d two power R r).2,?_⟩
  intro live
  obtain ⟨b,j,S,T,size,double,s,v,split⟩ :=
    branch_match_divide w ee face sq miss turn t n d two power live R r
  obtain ⟨p,hp,step⟩ := branch_inquiry_predecessor w t j b two size
  have inside (A : X → X → Prop) (a : level b S A) := ((split A).1.mpr (.inl a))
  obtain ⟨ok,check⟩ := branch_match_check w ee face sq miss turn d (branch_count w two power).1
    R b S (branch_count w two size).1 s inside
  exact ⟨b,j,p,S,T,size,double,hp,step,s,v,split,ok,check,fun h hh =>
    ⟨branch_match_decide w ee back face sq miss turn t n d two power R r j b size S T s v split h hh,
      branch_match_make w ee back face sq miss turn t n d two power R r j b size S s inside p hp step h hh⟩⟩

#print axioms branch_match_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
