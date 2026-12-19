import BranchReturnChoice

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

/-- Form the required parent from the question itself. Move the
    requested row through the comparison table and use its pairing
    with the requested column. The equality holds for every candidate,
    without assuming that the question has any successful answer. -/
theorem branch_query (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    ∀ S, SameViews Q S → ∀ i j,
      (∃ x, move S i x) ∧
      (∀ x, move S i x → target S i j x j ∧
        ∀ A, SameViews Q A → (A x j ↔ equal (target S i j) A)) ∧
      ∀ V, SameViews Q V → (query S i j V ↔ equal (target S i j) (ReadThrough Q V V)) := by
  intro equal move query target S s i j
  obtain ⟨x,ix⟩ := views_row (views_reverse s) i
  have pin (x : X) (ix : move S i x) :
      target S i j x j ∧ ∀ A, SameViews Q A → (A x j ↔ equal (target S i j) A) := by
    obtain ⟨p,xj,_⟩ := ap_total w x j
    have hit : target S i j x j := ⟨x,p,ix,xj,xj⟩
    refine ⟨hit,?_⟩
    intro A a
    refine ⟨?_,fun eq => (eq x j).mp hit⟩
    intro cell
    obtain ⟨_,b,v,_,_,row,_⟩ := branch_level w ee a cell
    intro u l
    constructor
    · rintro ⟨y,q,iy,yj,z⟩
      have yx : SameRow Q y x := fun g => (iy g).symm.trans (ix g)
      have qb := ap_unique w (ap_compat w yj yx am_refl am_refl) v
      exact (row u l).mpr (ap_compat w z am_refl am_refl qb)
    exact fun h => ⟨x,b,ix,v,(row u l).mp h⟩
  refine ⟨⟨x,ix⟩,pin,?_⟩
  intro V v
  have a := views_product w.1 v v
  obtain ⟨out,via⟩ := branch_cross_product w ee back face sq miss _ S a s
  have step := (via V ⟨v,fun _ _ => Iff.rfl⟩).2 i j
  exact (step.trans (out i j)).trans ((views_through a ix).trans ((pin x ix).2 _ a))

/-- Decide membership of the required parent by the entry test at
    the moved row. This also covers a pairing at the origin. -/
theorem branch_query_test (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    ∀ d, rc_count Q e o d → ∀ R S, SameViews Q R → SameViews Q S → ∀ i j,
      (level d R (target S i j) ∨ ¬ level d R (target S i j)) ∧
      ∀ x, move S i x →
        (level d R (target S i j) ↔ ∃ A, level d R A ∧ A x j) := by
  intro move stage level target d hd R S r s i j
  obtain ⟨⟨x,ix⟩,pin,_⟩ := branch_query w ee back face sq miss S s i j
  have law (y : X) (iy : move S i y) :
      level d R (target S i j) ↔ ∃ A, level d R A ∧ A y j := by
    refine ⟨fun a => ⟨_,a,(pin y iy).1⟩,?_⟩
    rintro ⟨A,a,h⟩
    have eq := ((pin y iy).2 A (branch_last Q e o d R A a)).mp h
    exact branch_change Q e o d R A _ a (fun u v => (eq u v).symm)
  refine ⟨?_,law⟩
  rcases branch_occurs w ee d hd R r x j with yes|no
  · exact .inl ((law x ix).mpr yes)
  exact .inr (fun h => no ((law x ix).mp h))

#print axioms branch_query
#print axioms branch_query_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
