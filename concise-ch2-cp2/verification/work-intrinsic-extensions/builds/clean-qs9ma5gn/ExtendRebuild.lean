import ExtendContrast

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

variable {F : X → X → X}

/- With the readout fixed, reproducing the original cell once suffices
   for every ordered incidence. With the offset fixed, the original
   equation only covered the unordered ones across all readouts. -/
theorem ordered_iff (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (u : RankTest.Readout F e o U) :
    let K := Entries F
    let P := Links K
    Redo K e U e t o ↔
      ∀ x y, (Radial P e x ∧ Radial P e y ∧ F x y=o) ↔ ∃ c, PairAt K e t U c x y := by
  intro K P
  constructor
  · intro entry
    obtain ⟨z,hz⟩ := redo_hit r entry (.inl r.spine.unit)
    exact pair_onto r h u hz
  intro all
  obtain ⟨c,q⟩ := (all e t).mp ⟨.inl rfl,pair_partner r h⟩
  exact ⟨c,e,t,q.1,q.2,(pair_partner r h).2⟩

theorem one_pair_iff (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (u : RankTest.Readout F e o U) :
    let K := Entries F
    (∃ c x y, PairAt K e t U c x y) ↔ Agree K (Redo K e U) := by
  intro K
  apply Iff.trans _ (one_zero_iff F r ((copy_two F r).mp ⟨_,h⟩) u (pair_partner r h).2)
  constructor
  · rintro ⟨c,x,y,q⟩
    exact ⟨c,x,y,q.1,q.2,(pair_label r h u q).2.2⟩
  rintro ⟨c,x,y,a,b,_⟩
  exact ⟨c,x,y,a,b⟩

theorem exchange_iff (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t) :
    let K := Entries F
    Extends F e o t ↔ ∀ U, RankTest.Readout F e o U →
      ∀ x y z, (∀ k, Mark (Links K) e k → PrefixRedo K e U k x y z) ↔ Redo K e U x y z := by
  intro K
  have iffU {U} (u : RankTest.Readout F e o U) :=
    (one_pair_iff r h u).trans ((redo_iff F r
      ((trace_iff r.source.diagonal.tests).mp ((readout_iff F r).mp u))).trans
        (finite_exchange F r ((trace_iff r.source.diagonal.tests).mp
          ((readout_iff F r).mp u))).symm)
  exact ⟨fun a _ u => (iffU u).mp (a _ u),fun a _ u => (iffU u).mpr (a _ u)⟩

theorem rebuild (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (g : Extends F e o t) (u : RankTest.Readout F e o U) :
    let K := Entries F
    let P := Links K
    Agree K (Redo K e U) ∧
    (∀ k, Mark P e k → Agree K (PrefixRedo K e U k)) ∧
    (∃ c M N, (c=o ∨ c=e) ∧ (∀ k, Mark P e k → Pass K e U c k M N) ∧
      ∀ x y z, K x y z ↔ ∃ a b, M x a ∧ N y b ∧ K a b z) ∧
    (∀ x y, (Radial P e x ∧ Radial P e y ∧ F x y=o) ↔ ∃ c, PairAt K e t U c x y) ∧
    ∃ z d, Intersects P e U z ∧ Radial P e d ∧ Projective.plus P e d z o ∧
      (∀ c, Radial P e c → ((∃ x y, PairAt K e t U c x y) ↔ c≠d)) ∧
      ∀ c x y, PairAt K e t U c x y ↔ Projective.plus P e c z x ∧ Radial P e y ∧ F x y=o := by
  intro K P
  have run := (trace_iff r.source.diagonal.tests).mp ((readout_iff F r).mp u)
  have agree := (one_pair_iff r h u).mp (g U u)
  have contact := (agree e t o).mp (pair_partner r h).2
  obtain ⟨z,hit⟩ := (extends_iff F r).mp g U u
  obtain ⟨d,rd,dz,miss⟩ := missing_offset r h u hit
  exact ⟨agree,fun _ => finite_redo r run,one_to_all r run (.inl r.spine.unit) contact,
    (ordered_iff r h u).mp contact,z,d,hit,rd,dz,miss,fun _ _ _ => pair_translate r h u hit⟩

#print axioms ordered_iff
#print axioms one_pair_iff
#print axioms exchange_iff
#print axioms rebuild
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
