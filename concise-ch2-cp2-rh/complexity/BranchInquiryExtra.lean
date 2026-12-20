import BranchInquiryIdentity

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

/-- One candidate always passes. A distinct candidate
    passes only in the absence of all marks. This separates
    checking a proposed candidate from checking one's own output. -/
theorem branch_inquiry_extra (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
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
    let apartOff := fun d R L =>
      ∀ A, level d R A → ∀ T, agreeable L off T → ¬ agreeable L (point A) T
    let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
      U e e ↔ B F
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    let construction := fun C J h m S V => delivers C J h (candidate m S V)
    let extraTask := fun d R A F B => equal A B ∨ ¬ finds d R F
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∃ A B, level t Q A ∧ level t Q B ∧ ¬ equal A B ∧
        legal d R t Q (extraTask d R A) ∧
        (∀ C J h, rc_count Q e o h → construction C J h t Q (extraTask d R A)) ∧
        apartOff d R (markedBit (fun F => extraTask d R A F B)) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro off point inquiries agreeable delivers apartOff markedBit candidate construction extraTask
  intro t n d two power R r
  obtain ⟨A,B,a,b,ne⟩ := branch_height_tags w ee t two
  obtain ⟨pick,select⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  have law : legal d R d R (fun F => F) :=
    ⟨fun _ f => ⟨fun U V _ eq => f.1 U V eq,f.2⟩,fun _ _ _ _ eq => eq⟩
  have hit := (branch_height_definite Q e o ee d R d R r pick select _ law).1
  refine ⟨A,B,a,b,ne,⟨?_,?_⟩,?_,?_⟩
  · intro F f
    constructor
    · intro U V _ eq
      constructor
      · rintro (yes|no)
        · exact .inl (fun i j => (yes i j).trans (eq i j))
        exact .inr no
      rintro (yes|no)
      · exact .inl (fun i j => (yes i j).trans (eq i j).symm)
      exact .inr no
    intro U u
    rcases (branch_table_test w ee t Q A a).2 U u with same|apart
    · exact .inl (.inl same)
    rcases hit.1 F f with yes|no
    · exact .inr (fun p => (p.resolve_left apart) yes)
    exact .inl (.inr no)
  · intro F G f g eq U _
    have same := hit.2 F G f g eq
    constructor
    · rintro (p|no)
      · exact .inl p
      exact .inr (fun q => no (same.mpr q))
    rintro (p|no)
    · exact .inl p
    exact .inr (fun q => no (same.mp q))
  · intro C J h hh
    exact ⟨fun _ => A,fun _ leaf _ => leaf _ A hh,
      fun _ _ U eq => ⟨branch_change Q e o t Q A U a eq,fun _ => .inl eq⟩⟩
  intro U u T empty one
  have no : ¬ finds d R off := by
    rintro ⟨_,_,p⟩
    exact p ee
  have yes := (empty T (fun _ _ => Iff.rfl)).mpr (.inr no)
  have bad := (one T (fun _ _ => Iff.rfl)).mp yes
  exact (bad.resolve_left ne) ⟨U,u,fun _ _ => Iff.rfl⟩

#print axioms branch_inquiry_extra
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
