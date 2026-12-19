import BranchOverlaySupport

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

/-- Reading the pooled relation back through the unit gives a table
    of the supplied form with exactly the required responses. Turning
    failure into a witness here uses the separate branching proof. -/
theorem branch_restored (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let overlay := fun m R B (T : X → X → Prop) i j =>
      T i j ∨ level m R (target Q i j) ∧ avoids B (target Q i j)
    let records := fun m R B T A => named A ∧
      ∀ j, query Q e j A ↔ query Q e j (overlay m R B T)
    let restored := fun m R B T => ReadThrough Q (overlay m R B T) Q
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R B T, SameViews Q R → binary m R (avoids B) → SameViews Q T →
        records m R B T (restored m R B T) ∧
        (finds m R (avoids B) ↔ blank (restored m R B T)) ∧
        (finds m R (avoids B) ↔ ¬ named (overlay m R B T)) ∧
        (¬ finds m R (avoids B) ↔ equal (restored m R B T) T) := by
  intro equal move stage level stable binary finds blank named query target avoids overlay records restored
  intro t n d m two power dd R B T r b v
  have hd := (branch_power_cancel w two power).1
  obtain ⟨test,find,_⟩ := (branch_earlier_answers w ee back face sq miss turn).2 d m hd dd R B
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  have ok := test.mp b
  obtain ⟨a,hit,_⟩ := rule R _ r ok
  have cases : finds m R (avoids B) ∨ ¬ finds m R (avoids B) := by
    rcases ok.2 _ a with p|p
    · exact .inl (find.mpr (hit.mp p))
    exact .inr (fun h => p (hit.mpr (find.mp h)))
  obtain ⟨inside,_,_,out⟩ := branch_overlay_return w ee back face sq miss turn d m hd dd R B T v
  have law := (branch_named_return w ee back face sq miss turn d m hd dd R B T v
    (restored m R B T)).1
  have cell (i j : X) := (out Q (views_self Q) i j).1
  obtain ⟨k,p⟩ := (branch_identify w ee v).1
  have same : ¬ finds m R (avoids B) ↔ equal (restored m R B T) T := by
    refine ⟨?_,fun eq => ((cell e k).mp ((eq e k).mpr p)).1⟩
    intro no i j
    exact (cell i j).trans (Iff.trans ⟨fun h => h.2,fun h => ⟨no,h⟩⟩ (views_right_unit v i j))
  rcases cases with yes|no
  · have nil : blank (restored m R B T) := fun i j h => ((cell i j).mp h).1 yes
    exact ⟨law.mpr (.inr ⟨fun h => h yes,nil⟩),⟨fun _ => nil,fun _ => yes⟩,
      ⟨fun _ h => inside.mp h yes,fun _ => yes⟩,same⟩
  have eq := same.mp no
  exact ⟨law.mpr (.inl ⟨no,.inl (fun i j => (eq i j).symm)⟩),
    ⟨fun h => (no h).elim,fun h => (h e k ((eq e k).mpr p)).elim⟩,
    ⟨fun h => (no h).elim,fun h => (h (inside.mpr no)).elim⟩,same⟩

#print axioms branch_restored
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
