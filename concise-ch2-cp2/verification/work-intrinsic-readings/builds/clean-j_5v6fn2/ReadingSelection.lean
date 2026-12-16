import ReadingFixed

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- An unmarked ternary relation. The frame, the motion and the readings
   are internal witnesses. Only a single diagonal cell must be univalent. -/
def Selected (K : X → X → X → Prop) :=
  ∃ e f o, let P := Links K
    let M := RowQuadrance P e f o
    OrbitSource K e f o ∧ HasReturn P K e f o ∧ (∀ u v, K e e u → K e e v → u=v) ∧
    MovesFrame P e f ∧ Distinguishes P e M ∧ Recurrent P e M ∧ Contacts P e M

theorem selection (K : X → X → X → Prop) :
    Selected K ↔ Flow.ClosedTable K ∧ WholeComparison K := by
  apply Iff.trans _ closed_return_iff.symm
  constructor
  · rintro ⟨e,f,o,s,t,one,v⟩
    have r := orbit_selection.mpr ⟨s,t,one⟩
    have g : RowGraph (Links K) e f o (RowQuadrance (Links K) e f o) :=
      .inl fun _ _ _ => Iff.rfl
    obtain ⟨i,b⟩ := (Readings.frame_iff s.diagonal.tests g).mp v
    exact ⟨e,f,o,i,r,(repaired_full r).mp b⟩
  rintro ⟨e,f,o,i,r,t⟩
  obtain ⟨s,v,one⟩ := orbit_selection.mp r
  have g : RowGraph (Links K) e f o (RowQuadrance (Links K) e f o) :=
    .inl fun _ _ _ => Iff.rfl
  exact ⟨e,f,o,s,v,one,(Readings.frame_iff s.diagonal.tests g).mpr ⟨i,(repaired_full r).mpr t⟩⟩

theorem selection_function (F : X → X → X) :
    (∃ e f o, let K := Entries F
      let P := Links K
      let M := RowQuadrance P e f o
      OrbitSource K e f o ∧ HasReturn P K e f o ∧ MovesFrame P e f ∧
      Distinguishes P e M ∧ Recurrent P e M ∧ Contacts P e M) ↔
    Flow.ClosedTable (Entries F) ∧ WholeComparison (Entries F) := by
  apply Iff.trans _ (selection (Entries F))
  constructor
  · rintro ⟨e,f,o,s,t,v⟩
    exact ⟨e,f,o,s,t,fun _ _ a b => Eq.trans (Eq.symm a) b,v⟩
  rintro ⟨e,f,o,s,t,_,v⟩
  exact ⟨e,f,o,s,t,v⟩

theorem selected_wlpo (a : Selected K) (v : Nat → Bool) :
    (∀ n, v n=false) ∨ ¬ (∀ n, v n=false) := by
  obtain ⟨d,w⟩ := (selection K).mp a
  obtain ⟨_,_,_,_,g⟩ := closed_compact d (whole_no_pole w)
  exact realization_wlpo w g v

#print axioms Selected
#print axioms selection
#print axioms selection_function
#print axioms selected_wlpo
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
