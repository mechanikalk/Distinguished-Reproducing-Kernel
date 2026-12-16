import ExtendOffsets

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X} {d : X}

theorem profile_changes (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (u : RankTest.Readout F e o U) (rc : Radial (Links (Entries F)) e c)
    (rd : Radial (Links (Entries F)) e d) (ne : c≠d) :
    let A := PairAt (Entries F) e t U
    (∃ z, Intersects (Links (Entries F)) e U z) ↔
      ∃ x y, (A c x y ∧ ¬ A d x y) ∨ (A d x y ∧ ¬ A c x y) := by
  intro A
  constructor
  · rintro ⟨z,hit⟩
    obtain ⟨b,rb,_,g⟩ := missing_offset r h u hit
    rcases axis_split r.spine rc rb with eq|live
    · obtain ⟨x,y,v⟩ := (g d rd).mpr (fun db => ne (eq.trans db.symm))
      exact ⟨x,y,.inr ⟨v,fun w => ne ((pair_function r h u w v).1.mpr rfl)⟩⟩
    obtain ⟨x,y,v⟩ := (g c rc).mpr live
    exact ⟨x,y,.inl ⟨v,fun w => ne ((pair_function r h u v w).1.mpr rfl)⟩⟩
  rintro ⟨_,_,⟨g,_⟩|⟨g,_⟩⟩
  · obtain ⟨z,_,hit⟩ := (survives_unit r g.1).2
    exact ⟨z,hit⟩
  obtain ⟨z,_,hit⟩ := (survives_unit r g.1).2
  exact ⟨z,hit⟩

/- If these two responses agree as relations, they are both empty.
   This argument uses no proposition extensionality. -/
theorem equal_iff_missing (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (u : RankTest.Readout F e o U) (rc : Radial (Links (Entries F)) e c)
    (rd : Radial (Links (Entries F)) e d) (ne : c≠d) :
    let A := PairAt (Entries F) e t U
    (∀ x y, A c x y ↔ A d x y) ↔ ¬ ∃ z, Intersects (Links (Entries F)) e U z := by
  intro A
  constructor
  · intro eq hit
    obtain ⟨x,y,⟨v,n⟩|⟨v,n⟩⟩ := (profile_changes r h u rc rd ne).mp hit
    · exact n ((eq x y).mp v)
    exact n ((eq x y).mpr v)
  intro no x y
  have none (a) (g : A a x y) : False := by
    obtain ⟨z,_,hit⟩ := (survives_unit r g.1).2
    exact no ⟨_,hit⟩
  exact ⟨fun v => (none _ v).elim,fun v => (none _ v).elim⟩

theorem test_at_marks (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t) :
    Extends F e o t ↔
    ∀ U, RankTest.Readout F e o U →
      let A := PairAt (Entries F) e t U
      ∃ x y, (A o x y ∧ ¬ A e x y) ∨ (A e x y ∧ ¬ A o x y) := by
  have ne : o≠e := fun eq => r.spine.unit (eq ▸ r.spine.origin)
  have test := fun {V} (v : RankTest.Readout F e o V) =>
    profile_changes r h v (zero_axis r.spine.origin) (.inl rfl) ne
  exact (extends_iff F r).trans
    ⟨fun a _ u => (test u).mp (a _ u),fun b _ u => (test u).mpr (b _ u)⟩

theorem negative_at_marks (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (u : RankTest.Readout F e o U) :
    let A := PairAt (Entries F) e t U
    (¬ ∀ x y, A o x y ↔ A e x y) ↔ ¬ ¬ ∃ z, Intersects (Links (Entries F)) e U z := by
  have ne : o≠e := fun eq => r.spine.unit (eq ▸ r.spine.origin)
  have j := equal_iff_missing r h u (zero_axis r.spine.origin) (.inl rfl) ne
  exact ⟨fun n no => n (j.mpr no),fun nn eq => nn (j.mp eq)⟩

#print axioms profile_changes
#print axioms equal_iff_missing
#print axioms test_at_marks
#print axioms negative_at_marks
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
