import BranchMatchPlan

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

/-- On a contained part, test every parent to decide.
    To construct a witness when one exists, retain one untested
    parent as the last answer. -/
theorem branch_match_upper (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let construction := fun C J h m S V => delivers C J h (candidate m S V)
    let decision := fun C J h m S V => delivers C J h (markedBit (fun F => finds m S (V F)))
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
    let matchMake := fun d R m S V h => construction (oneSource d R) (matchTests d R) h m S V
    let matchDecide := fun d R m S V h => decision (oneSource d R) (matchTests d R) h m S V
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        ∀ j b, rpow_at Q e o t j b → ∀ S, SameViews Q S →
          (∀ A, level b S A → level d R A) → ∀ h, rc_count Q e o h →
          (¬ ro_less Q e o h b → matchDecide d R d R (portion b S) h) ∧
          ∀ p, IntrinsicSum Q p e b → ¬ ro_less Q e o h p →
            matchMake d R d R (portion b S) h := by
  intro equal move stage level stable binary finds blank named contact
  intro appears oneSource raw flip inquiries agreeable delivers markedBit candidate construction
  intro decision siblings matchTerm matchTests portion matchMake matchDecide
  intro t n d two power R r j b size S s inside h hh
  have inputs : ∀ F, oneSource d R F → binary b S F :=
    fun F f => ⟨f.1.1,fun A a => f.1.2 A (inside A a)⟩
  have run := branch_match_plan w ee face sq miss turn d (branch_count w two power).1
    R b S inside h hh
  constructor
  · intro room
    refine run _ (branch_inquiry_full w ee t j b two size S s _ h _
      ?_ ⟨fun _ _ => ¬ Q e e,?_⟩ room)
    · intro A a
      refine ⟨Q,?_⟩
      intro F f x U eq
      exact ⟨fun _ => ⟨A,inside A a,a,x⟩,fun _ => (eq e e).mp ee⟩
    intro F f no U eq
    refine ⟨fun y => ((eq e e).mpr y ee).elim,?_⟩
    rintro ⟨A,_,a,x⟩
    exact (no ⟨A,a,x⟩).elim
  intro p step room
  have use (A : X → X → Prop) (a : level b S A) (F : (X → X → Prop) → Prop)
      (f : oneSource d R F) (x : F A) : agreeable (candidate d R (portion b S)) F A := by
    intro U eq
    exact ⟨branch_change Q e o d R A U (inside A a) eq,fun _ =>
      ⟨branch_change Q e o b S A U a eq,(f.1.1 A U eq).mp x⟩⟩
  obtain ⟨A,a⟩ := (branch_sparse_domain w ee back face sq miss turn t j b two size S s).2.2.2.2
  refine run _ (branch_inquiry_omit w ee t j b p two size step S _ inputs h _
    (fun U u => ⟨U,use U u⟩) room A A a (use A a) ?_)
  intro F f none U eq
  refine ⟨branch_change Q e o d R A U (inside A a) eq,?_⟩
  rintro ⟨V,_,v,x⟩
  exact (none ⟨V,v,x⟩).elim

#print axioms branch_match_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
