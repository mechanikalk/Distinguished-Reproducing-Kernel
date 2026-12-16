import SignedFocusRich
import SignedAltRectangle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- In a proposed replacement of a single row, keep all positive
    contacts. If the new row touches the unit, the old one did too
    or an earlier directional comparison visibly fails. -/
def hs_unit_trial (Q : X → X → Prop) (e : X) :=
  ∀ x y, (∀ t, Q x t → Q y t) → Q y e →
    Q x e ∨ ∃ k, Aligned Q k x ∧ ¬ Aligned Q k y

/-- The weaker universal implication already excludes a single
    direction, with no decision procedure on comparisons. -/
theorem hs_unit_nonflat (zero : Origin Q o) (one : Q e e)
    (keep : ∀ x y, (∀ t, Q x t → Q y t) →
      (∀ k, Aligned Q k x → Aligned Q k y) → Q y e → Q x e) :
    ¬ ∀ z, Aligned Q e z := by
  intro all
  exact zero e (keep o e (fun t h => (zero t h).elim)
    (fun k _ => total_aligned_flip (all k)) one)

/-- The identity with the extra proposed image o ↦ e retains all
    positive contacts. An actual failed test supplies a direction. -/
theorem hs_unit_outside (zero : Origin Q o) (one : Q e e) (keep : hs_unit_trial Q e) :
    ∃ z, ¬ Aligned Q e z := by
  obtain ⟨z,_,off⟩ := (keep o e (fun t h => (zero t h).elim) one).resolve_left (zero e)
  exact ⟨z,fun al => off (total_aligned_flip al)⟩

/-- For a live row, keeping its contacts already determines all
    its answers. Use two contacts distinguished by the whole table. -/
theorem hs_unit_live (s : hs_focus Q e o) (one : Q e e)
    (nx : ¬ Origin Q x) (keep : ∀ t, Q x t → Q y t) : SameRow Q x y := by
  obtain ⟨a,b,ax,bx,diff⟩ := hs_focus_wide s
    ⟨e,e,rw_line.mp (.inl (fun _ => Iff.rfl)),one⟩ nx
  exact hs_focus_unique s diff ax bx
    (s.1 _ _ (keep a (s.1 _ _ ax))) (s.1 _ _ (keep b (s.1 _ _ bx)))

/-- Two fixed probes work simultaneously for every such trial.
    These probes are derived, never supplied with the trial. -/
theorem hs_unit_probes (s : hs_focus Q e o) (one : Q e e) :
    ∃ z, ¬ Aligned Q e z ∧ ∀ x y, (∀ t, Q x t → Q y t) → Q y e →
      Q x e ∨ (Aligned Q e x ∧ ¬ Aligned Q e y) ∨
        (Aligned Q z x ∧ ¬ Aligned Q z y) := by
  obtain ⟨z,off⟩ := hs_focus_outside s (hs_focus_live s)
  refine ⟨z,off,?_⟩
  intro x y keep ye
  rcases hs_focus_status s x with blank|nx
  · rcases hs_focus_split s e y with ey|apart
    · exact .inr (.inr ⟨total_aligned_flip (hs_col_blank blank z),fun zy =>
        off (hs_focus_join s (fun h => h e ye) ey (total_aligned_flip zy))⟩)
    exact .inr (.inl ⟨total_aligned_flip (hs_col_blank blank e),apart⟩)
  exact .inl ((hs_unit_live s one nx keep e).mpr ye)

theorem hs_unit_trials (s : hs_focus Q e o) (one : Q e e) : hs_unit_trial Q e := by
  obtain ⟨z,_,trial⟩ := hs_unit_probes s one
  intro x y keep ye
  rcases trial x y keep ye with xe|h|h
  · exact .inl xe
  · exact .inr ⟨e,h⟩
  exact .inr ⟨z,h⟩

theorem hs_unit_focus (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (one : Q e e) (keep : hs_unit_trial Q e)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (joint : hs_rectangle Q e) (g : hs_col_action Q G) (oe : G o e) :
    hs_focus Q e o := by
  obtain ⟨z,off⟩ := hs_unit_outside zero one keep
  exact ⟨sym,zero,fun al => hs_orbit_axes zero (hs_rectangle_single joint) al,
    turn,G,e,z,g,oe,off⟩

#print axioms hs_unit_trial
#print axioms hs_unit_nonflat
#print axioms hs_unit_outside
#print axioms hs_unit_live
#print axioms hs_unit_probes
#print axioms hs_unit_trials
#print axioms hs_unit_focus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
