import NativeIntrinsicBitsTruth
import NativeIntrinsicBitsChart

/-! The geometric bit is an idempotent under strip multiplication. Its equivalence to a proposition is a specification of the readout. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {P R H : Prop}

def BitValue (Q : X → X → Prop) (e f : X) (P : Prop) (x : X) :=
  StripBit Q e f x ∧ (P ↔ x=e)

theorem OrbitSource.bits (h : OrbitSource K e f o) : StripTruth (Links K) e f o :=
  strip_truth h.site.2.2 h.chart_operations.1

theorem StripTruth.one (t : StripTruth Q e f o) (P : Prop) :
    BitValue Q e f P e ↔ P :=
  ⟨fun b => b.2.mpr rfl,fun h => ⟨(t.2.1 e).mpr (.inr rfl),fun _ => rfl,fun _ => h⟩⟩

theorem StripTruth.zero (t : StripTruth Q e f o) (P : Prop) :
    BitValue Q e f P o ↔ ¬ P :=
  ⟨fun b h => t.1 (b.2.mp h),fun n =>
    ⟨(t.2.1 o).mpr (.inl rfl),fun h => (n h).elim,fun eq => (t.1 eq).elim⟩⟩

theorem StripTruth.readable (t : StripTruth Q e f o) (P : Prop) :
    (∃ x, BitValue Q e f P x) ↔ P ∨ ¬ P := by
  constructor
  · rintro ⟨x,b⟩
    rcases (t.2.1 x).mp b.1 with rfl|rfl
    · exact .inr ((t.zero P).mp b)
    exact .inl ((t.one P).mp b)
  exact fun h => h.elim (fun k => ⟨_,(t.one P).mpr k⟩) (fun n => ⟨_,(t.zero P).mpr n⟩)

theorem StripTruth.unique (t : StripTruth Q e f o)
    (a : BitValue Q e f P x) (b : BitValue Q e f P y) : x=y := by
  rcases (t.2.1 x).mp a.1 with rfl|rfl
  · exact ((t.2.1 y).mp b.1).resolve_right (fun h => (t.zero P).mp a (b.2.mpr h)) |>.symm
  exact (b.2.mp ((t.one P).mp a)).symm

#print axioms BitValue
#print axioms OrbitSource.bits
#print axioms StripTruth.one
#print axioms StripTruth.zero
#print axioms StripTruth.readable
#print axioms StripTruth.unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
