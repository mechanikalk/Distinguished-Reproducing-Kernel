import SignedExactKernel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

/-- Exchange the two arguments of alignment directly, before
    having any arithmetic or symmetry theorem. -/
theorem hs_exact_flip (h : Aligned Q x y) : Aligned Q y x := by
  obtain ⟨a,r|r,s⟩ := h
  · cases r
    exact ⟨y,.inl rfl,fun t => (s t).symm⟩
  exact ⟨x,.inr (fun ⟨t,yt,xt⟩ => r ⟨t,xt,(s t).mpr yt⟩),fun _ => Iff.rfl⟩

/-- A proposed extra output o ↦ e is compatible with all old
    directional comparisons exactly in the collapsed case. -/
theorem hs_exact_trial (zero : Origin Q o) :
    (∀ t, Aligned Q e t) ↔
      pmv_pair Q (fun x y => x = y ∨ (x = o ∧ y = e)) Eq := by
  have blank (k : X) : Aligned Q k o :=
    ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ => Iff.rfl⟩
  constructor
  · intro flat
    refine ⟨⟨fun x => ⟨x,.inl rfl⟩,fun y => ⟨y,.inl rfl⟩,?_⟩,
      ⟨fun x => ⟨x,rfl⟩,fun y => ⟨y,rfl⟩,?_⟩,?_⟩
    · rintro x y (rfl|⟨rfl,rfl⟩) k
      · exact Iff.rfl
      exact ⟨fun _ => hs_exact_flip (flat k),fun _ => blank k⟩
    · rintro x y rfl k
      exact Iff.rfl
    rintro x y u v (rfl|⟨rfl,rfl⟩) rfl hit
    · exact hit
    exact (zero _ hit).elim
  intro trial k
  have move := trial.1.2.2 (x := o) (y := e) (.inr ⟨rfl,rfl⟩) k
  exact hs_exact_flip (move.mp (blank k))

/-- On a collapsed contact table the candidate unit multiplication
    sends the blank to the unit. Conversely any such reading forces
    collapse, even when the coefficient is represented by the blank. -/
theorem hs_exact_collapse (zero : Origin Q o) :
    am_mul Q e o e o e ↔ ∀ t, Aligned Q e t := by
  constructor
  · rintro (⟨eq,_⟩|⟨H,J,p,_,oe⟩) t
    · exact ⟨t,.inr (fun ⟨u,eu,_⟩ => zero u ((eq u).mp eu)),fun _ => Iff.rfl⟩
    have blank : Aligned Q t o :=
      ⟨o,.inr (fun ⟨u,_,ou⟩ => zero u ou),fun _ => Iff.rfl⟩
    exact hs_exact_flip ((p.1.2.2 oe t).mp blank)
  intro flat
  exact .inr ⟨_,Eq,(hs_exact_trial zero).mp flat,.inl rfl,.inr ⟨rfl,rfl⟩⟩

/-- Only the output of one multiplication is tested. There is no
    premise that every candidate correspondence is a state change. -/
theorem hs_exact_nonflat (zero : Origin Q o) (hit : K x y o) (miss : ¬ K x y e)
    (returnAt : hs_rescale Q e o e K x y e → K x y e) :
    ¬ ∀ t, Aligned Q e t :=
  fun flat => miss (returnAt ⟨o,hit,(hs_exact_collapse zero).mpr flat⟩)

/-- The unit and blank must differ on any unchanged table with a
    constant row at a blank, without a separation hypothesis. -/
theorem hs_exact_distinct (zero : Origin (Links K) o) (unit : ConstantRow K o e)
    (eq : ∀ x y z, hs_rescale (Links K) e o e K x y z ↔ K x y z) :
    ¬ SameRow (Links K) e o := by
  intro eo
  have hit : K o o o := (eq o o o).mp ⟨e,unit o,.inl ⟨eo,fun _ => Iff.rfl⟩⟩
  exact zero o (.inl ⟨o,e,hit,unit⟩)

/-- The old zero reading need only be unambiguous up to rows. -/
theorem hs_exact_direction (zero : Origin (Links K) o) (unit : ConstantRow K o e)
    (hit : K x y o) (single : ∀ z, K x y z → SameRow (Links K) z o)
    (eq : ∀ x y z, hs_rescale (Links K) e o e K x y z ↔ K x y z) :
    ¬ ∀ t, Aligned (Links K) e t :=
  hs_exact_nonflat zero hit (fun h => hs_exact_distinct zero unit eq (single e h))
    (eq x y e).mp

#print axioms hs_exact_flip
#print axioms hs_exact_trial
#print axioms hs_exact_collapse
#print axioms hs_exact_nonflat
#print axioms hs_exact_distinct
#print axioms hs_exact_direction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
