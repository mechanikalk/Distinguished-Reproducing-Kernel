import BranchSupportGap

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

/-- A live row of one table cannot be included together with a row
    of a different table in a single row of the original relation.
    Two distinct contacts of each included row force the match. -/
theorem branch_included_rows (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    ∀ U V, SameViews Q U → SameViews Q V → ∀ i j, U i j →
      ∀ z, (∀ k, U i k → Q z k) → (∀ k, V i k → Q z k) → equal U V := by
  intro equal U V u v i j hit z first second
  obtain ⟨a,col⟩ := views_row (views_reverse (views_transpose u)) j
  obtain ⟨b,row⟩ := views_row (views_transpose v) a
  have other := (row i).mp ((col i).mp hit)
  have pin (T : X → X → Prop) (t : SameViews Q T) (k : X) (live : T i k)
      (inc : ∀ l, T i l → Q z l) : ∀ l, T i l ↔ Q z l := by
    obtain ⟨_,more,matchRow⟩ := (branch_match w ee t i).resolve_left (fun no => no.1 k live)
    obtain ⟨l,p,apart⟩ := (more k live).1
    exact ((matchRow k l live p apart).1 z).mpr ⟨w.1 _ _ (inc k live),w.1 _ _ (inc l p)⟩
  exact ((branch_identify w ee u).2 i j hit V v).mp ((pin V v b other second j).mpr (first j hit))

/-- Pool contacts by inclusion. The pool has the original views exactly
    for a nonempty family whose members agree. Enlarging a pool of
    distinct tables cannot restore the supplied alternatives. -/
theorem branch_joined_views (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let fits := fun F : (X → X → Prop) → Prop => ∀ U, F U → SameViews Q U
    let joined := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
    let agree := fun F : (X → X → Prop) → Prop => ∀ U V, F U → F V → equal U V
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let covers := fun A B : X → X → Prop => ∀ i j, B i j → A i j
    ∀ F, fits F →
      (∀ T, covers T (joined F) ↔ ∀ U, F U → covers T U) ∧
      (blank (joined F) ↔ ¬ ∃ U, F U) ∧
      (SameViews Q (joined F) ↔ (∃ U, F U) ∧ agree F) ∧
      (∀ T, named T → covers T (joined F) → agree F) ∧
      ∀ U, F U → (equal (joined F) U ↔ agree F) := by
  intro equal fits joined agree blank named covers F ok
  have least (T : X → X → Prop) : covers T (joined F) ↔ ∀ U, F U → covers T U := by
    refine ⟨fun h U p i j t => h i j ⟨U,p,t⟩,?_⟩
    rintro h i j ⟨U,p,t⟩
    exact h U p i j t
  have none : blank (joined F) ↔ ¬ ∃ U, F U := by
    constructor
    · rintro h ⟨U,p⟩
      obtain ⟨j,t⟩ := (branch_identify w ee (ok U p)).1
      exact h e j ⟨U,p,t⟩
    rintro no i j ⟨U,p,_⟩
    exact no ⟨U,p⟩
  have force (T : X → X → Prop) (t : named T) (h : covers T (joined F)) : agree F := by
    intro U V p q
    obtain ⟨j,hit⟩ := (branch_identify w ee (ok U p)).1
    obtain ⟨k,other⟩ := (branch_identify w ee (ok V q)).1
    have r := t.resolve_right (fun no => no e j (h e j ⟨U,p,hit⟩))
    have left := ((branch_identify w ee (ok U p)).2 e j hit T r).mp (h e j ⟨U,p,hit⟩)
    have right := ((branch_identify w ee (ok V q)).2 e k other T r).mp (h e k ⟨V,q,other⟩)
    exact fun i l => (left i l).trans (right i l).symm
  have collapse (U : X → X → Prop) (p : F U) : equal (joined F) U ↔ agree F := by
    refine ⟨fun eq => force U (.inl (ok U p)) (fun i j => (eq i j).mp),?_⟩
    intro a i j
    refine ⟨?_,fun t => ⟨U,p,t⟩⟩
    rintro ⟨V,q,t⟩
    exact (a V U q p i j).mp t
  refine ⟨least,none,?_,force,collapse⟩
  constructor
  · intro t
    obtain ⟨_,U,p,_⟩ := (branch_identify w ee t).1
    exact ⟨⟨U,p⟩,force _ (.inl t) (fun _ _ h => h)⟩
  rintro ⟨⟨U,p⟩,a⟩
  exact views_congr (ok U p) (fun i j => ((collapse U p).mpr a i j).symm)

#print axioms branch_included_rows
#print axioms branch_joined_views
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
