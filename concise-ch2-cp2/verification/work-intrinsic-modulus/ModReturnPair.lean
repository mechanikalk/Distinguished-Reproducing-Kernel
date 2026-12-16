import ModMixed

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell
open Seed Direction Generation Continuity AreaLaw Cycle
open NativeIncidencePlane (Origin Radial Plus Times)
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open PencilMoves (product_axis zero_axis)
open Concise.FieldModel.PhaseGrowth (SymmetricReturn)
open Probes (Entries)
variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {B : X → X → X} {e f o x y z a b c d r s t u v m w k i j : X}

/-- The same two labels are selected by either measurement graph
    and by requiring the phase times the self-adjoint exchange to be
    a total, table-preserving skew operator. No field or row decoder. -/
theorem return_pair (r : ReturnsAt K e f o) (reports : Repeat.Reports K e o) :
    let Q := Links K
    let H := Cycle.Exchange Q e f
    (∀ a b c d t, H a b → H c d →
      (Projective.pairing Q e b c t ↔ Projective.pairing Q e a d t)) ∧
    ∃ i j, OrthogonalOutputs K i j ∧ i ≠ j ∧
      (∀ L, OrbitMeasure K L → ∀ t, TablePhase L t ↔ t=i ∨ t=j) ∧
      ∀ t, let A := TurnExchange Q e f t
        ((t=i ∨ t=j) ↔ (∀ x, ∃ y, A x y) ∧
          (∀ a b c d z, A a b → A c d → (K a c z ↔ K b d z)) ∧
          ∀ a b c d u v, A a b → A c d → Projective.pairing Q e b c u →
            Projective.pairing Q e a d v → Plus Q e f u v o) ∧
        ((t=i ∨ t=j) → ∀ x z,
          ((∃ y, A x y ∧ A y z) ↔ IntrinsicSum Q x z o) ∧
          ((∃ a b c, A x a ∧ A a b ∧ A b c ∧ A c z) ↔ SameRow Q x z)) := by
  intro Q H
  obtain ⟨i,j,orth⟩ := (Cycle.roots r).mpr (Repeat.roots r reports)
  obtain ⟨ne,only⟩ := Cycle.orientations r orth
  refine ⟨fun _ _ _ _ t h k => exchange_adjoint (Release.geometry r).1 h k t,
    i,j,orth,ne,fun _ g => (RootCell.orientations r orth g).2.1,?_⟩
  intro t A
  refine ⟨(only t).symm.trans ((Cycle.phase_iff r).trans (exchange_operator r)),?_⟩
  intro choice x z
  obtain ⟨u,test⟩ := (only t).mpr choice
  exact ⟨exchange_twice r test,exchange_four r test⟩

/-- On the original carrier, the script law supplies a phase-modified
    exchange. In both product orders with the original exchange,
    the result is the scalar phase itself. -/
theorem scripted_pair (p : Repeat.Law K e f o) :
    let Q := Links K
    let H := Cycle.Exchange Q e f
    ∃ i, let A := TurnExchange Q e f i
      (∀ x, ∃ y, H x y) ∧ (∀ x, ∃ y, A x y) ∧
      (∀ x y u v t, H x u → H y v → (Projective.pairing Q e u y t ↔ Projective.pairing Q e x v t)) ∧
      (∀ a b c d u v, A a b → A c d → Projective.pairing Q e b c u →
        Projective.pairing Q e a d v → Plus Q e f u v o) ∧
      (∀ a b c d t, H a b → H c d → (K a c t ↔ K b d t)) ∧
      (∀ a b c d t, A a b → A c d → (K a c t ↔ K b d t)) ∧
      (∀ x z, ((∃ y, A x y ∧ H y z) ↔ ProjectiveScale Q e i x z) ∧
        ((∃ y, H x y ∧ A y z) ↔ ProjectiveScale Q e i x z)) ∧
      (∀ x z, (∃ y, A x y ∧ A y z) ↔ IntrinsicSum Q x z o) ∧
      ∀ x z, (∃ a b c, A x a ∧ A a b ∧ A b c ∧ A c z) ↔ SameRow Q x z := by
  intro Q H
  obtain ⟨r,reports,_⟩ := (Repeat.criterion K).mp p
  have s := (Release.geometry r).1
  obtain ⟨self,i,j,_,_,_,all⟩ := return_pair r reports
  obtain ⟨total,keep,skew⟩ := (all i).1.mp (.inl rfl)
  have cycle := (all i).2 (.inl rfl)
  refine ⟨i,exchange_total s,total,fun x y u v => self x u y v,skew,fun _ _ _ _ t h k => exchange_table r h k t,
    keep,?_,fun x z => (cycle x z).1,fun x z => (cycle x z).2⟩
  intro x z
  constructor
  · constructor
    · rintro ⟨y,h,g⟩
      exact (slide s g).mp h
    intro turn
    obtain ⟨y,g⟩ := exchange_total s z
    exact ⟨y,(slide s (exchange_reverse g)).mpr turn,exchange_reverse g⟩
  constructor
  · rintro ⟨y,h,g⟩
    obtain ⟨w,k⟩ := exchange_total s z
    exact (exchange_scale s h k i).mpr ((slide s k).mp g)
  intro turn
  obtain ⟨y,g⟩ := exchange_total s x
  exact ⟨y,g,x,exchange_reverse g,turn⟩

#print axioms return_pair
#print axioms scripted_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell
