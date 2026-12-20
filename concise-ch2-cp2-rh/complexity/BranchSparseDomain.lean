import BranchSparseIndex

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

/-- The contact inputs contain every singleton and the empty
    marking. Adding one independent mark at a fixed parent permits a
    collision with any other parent, yet keeps a witness available. -/
theorem branch_sparse_domain (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let skip := fun A (F : (X → X → Prop) → Prop) U => F U ∧ ¬ equal A U
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let withReserve := fun d R A F => binary d R F ∧ sparse d R (skip A F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        basic d R (binary d R) ∧ basic d R (oneSource d R) ∧
        (∀ F, oneSource d R F → sparse d R F) ∧
        (∀ A, level d R A → basic d R (withReserve d R A) ∧
          (∀ F, oneSource d R F → withReserve d R A F) ∧
          ∀ B, level d R B → withReserve d R A (fun U => point A U ∨ point B U)) ∧
        ∃ A, level d R A := by
  intro equal move stage level stable binary blank named off point
  intro sparse basic skip contact appears oneSource withReserve
  intro t n d two power R r
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have all : basic d R (binary d R) := ⟨zero,branch_table_test w ee d R⟩
  have source := branch_sparse_native w ee back face sq miss turn t n d two power R r
  have one : basic d R (oneSource d R) := by
    refine ⟨⟨zero,(source off zero).1.mp ?_⟩,?_⟩
    · exact fun _ _ _ _ x _ => (x ee).elim
    intro A a
    have v := all.2 A a
    exact ⟨v,(source _ v).1.mp (fun _ _ _ _ x y i j => (x i j).symm.trans (y i j))⟩
  have thin (F : (X → X → Prop) → Prop) (f : oneSource d R F) : sparse d R F :=
    (source F f.1).1.mpr f.2
  refine ⟨all,one,thin,?_,?_⟩
  · intro A a
    have includeOne (F : (X → X → Prop) → Prop) (f : oneSource d R F) : withReserve d R A F :=
      ⟨f.1,fun U V u v x y => thin F f U V u v x.1 y.1⟩
    refine ⟨⟨includeOne off one.1,fun B b => includeOne _ (one.2 B b)⟩,includeOne,?_⟩
    intro B b
    have x := all.2 A a
    have y := all.2 B b
    constructor
    · constructor
      · intro U V eq
        have l := x.1 U V eq
        have h := y.1 U V eq
        constructor
        · rintro (p|p)
          · exact .inl (l.mp p)
          exact .inr (h.mp p)
        rintro (p|p)
        · exact .inl (l.mpr p)
        exact .inr (h.mpr p)
      intro U u
      rcases x.2 U u with p|p
      · exact .inl (.inl p)
      rcases y.2 U u with q|q
      · exact .inl (.inr q)
      exact .inr (fun h => q (h.resolve_left p))
    intro U V _ _ l h i j
    have bu : equal B U := l.1.resolve_left l.2
    have bv : equal B V := h.1.resolve_left h.2
    exact (bu i j).symm.trans (bv i j)
  obtain ⟨hd,nz,_⟩ := branch_count w two power
  obtain ⟨I,full,onto,_⟩ := branch_index_level w ee t n d two power R r
  have od := (roc_gap w (rc_null am_refl) hd).mpr
    ⟨d,hd,nz,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩
  obtain ⟨A,a⟩ := full o (rc_null am_refl) od
  exact ⟨A,(onto A).mpr ⟨o,a⟩⟩

#print axioms branch_sparse_domain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
