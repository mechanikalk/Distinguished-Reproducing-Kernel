import BranchFootParents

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

/-- The parents which change a question's answer from the blank
    form a definite, indexed part of the level. The part counts each
    parent only once, even if it has many names. -/
theorem branch_foot_changes (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let changes := fun d R (B : ((X → X → Prop) → Prop) → Prop) A =>
      level d R A ∧ ¬ (B off ↔ B (point A))
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ B, respectsMarks d R B →
        binary d R (changes d R B) ∧ ∃ c, within d c ∧ indexed c (changes d R B) := by
  intro equal move stage level stable binary sameOn indexed blank named
  intro off point contact appears oneSource respectsMarks within changes
  intro t n d two power R r B test
  have base := (branch_sparse_domain w ee back face sq miss turn t n d two power R r).2.1
  have carry (A U : X → X → Prop) (eq : equal A U) (x : changes d R B A) :
      changes d R B U := by
    have u := branch_change Q e o d R A U x.1 eq
    have same := test.2 _ _ (base.2 A x.1) (base.2 U u)
      (fun V _ => ⟨fun p i j => (eq i j).symm.trans (p i j),
        fun q i j => (eq i j).trans (q i j)⟩)
    exact ⟨u,fun b => x.2 (b.trans same.symm)⟩
  have bits : binary d R (changes d R B) := by
    refine ⟨fun A U eq => ⟨carry A U eq,carry U A (fun i j => (eq i j).symm)⟩,?_⟩
    intro A a
    rcases test.1 off base.1 with y|n
    · rcases test.1 _ (base.2 A a) with h|k
      · exact .inr (fun p => p.2 ⟨fun _ => h,fun _ => y⟩)
      exact .inl ⟨a,fun p => k (p.mp y)⟩
    rcases test.1 _ (base.2 A a) with h|k
    · exact .inl ⟨a,fun p => n (p.mpr h)⟩
    exact .inr (fun p => p.2 ⟨fun x => (n x).elim,fun x => (k x).elim⟩)
  obtain ⟨c,hc,le,I,fill,onto,faith⟩ := branch_span_subset w ee d R (branch_count w two power).1
    (branch_index_level w ee t n d two power R r) _ bits
  exact ⟨bits,c,⟨hc,le⟩,I,fill,fun A =>
    Iff.trans ⟨fun p => ⟨p.1,p⟩,fun p => p.2⟩ (onto A),faith⟩

#print axioms branch_foot_changes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
