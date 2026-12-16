import FiniteEntry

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

namespace Survival
open ExtensionTest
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

/- On a single readout the only alternative to a meeting is a
   recomputation supported on the single input (o,o). -/
theorem distinct_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (read : RankTest.Readout F e o U) :
    let K := Entries F
    (∃ x y z, x≠y ∧ Redo K e U x y z) ↔ ∃ v, Intersects (Links K) e U v := by
  intro K
  constructor
  · rintro ⟨x,y,z,ne,h⟩
    apply redo_hit r h
    rcases nonzero_input r.spine x with a|a
    · exact .inr (fun b => ne ((r.spine.pin a).trans (r.spine.pin b).symm))
    exact .inl a
  rintro ⟨_,hit⟩
  have run := (trace_iff r.source.diagonal.tests).mp ((readout_iff F r).mp read)
  exact ⟨o,e,e,fun a => r.spine.unit (a ▸ r.spine.origin),redo_cover r run hit (r.1.1 e)⟩

/- Even if a readout does not meet a point, copying prevents it from
   generating spurious labels. This controls the leftover cell too. -/
theorem singleton_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) :
    let K := Entries F
    (¬ ∃ v, Intersects (Links K) e U v) ↔
      ∀ x y z, Redo K e U x y z → x=o ∧ y=o ∧ z=e := by
  intro K
  have run := (trace_iff r.source.diagonal.tests).mp ((readout_iff F r).mp read)
  refine (null_test r run).trans ?_
  constructor
  · intro h x y z v
    obtain ⟨a,b⟩ := h x y z v
    obtain rfl := r.spine.pin a
    obtain rfl := r.spine.pin b
    have w := no_new_entries F r ((copy_two F r).mp ⟨t,cp⟩) read v
    exact ⟨rfl,rfl,w.symm.trans (r.1.1 _)⟩
  intro h x y z v
  obtain ⟨a,b,_⟩ := h x y z v
  exact ⟨a.symm ▸ r.spine.origin,b.symm ▸ r.spine.origin⟩

theorem full_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) :
    let K := Entries F
    Agree K (Redo K e U) ↔ ∃ x y z, x≠y ∧ Redo K e U x y z := by
  intro K
  have run := (trace_iff r.source.diagonal.tests).mp ((readout_iff F r).mp read)
  apply Iff.trans _ (distinct_iff F r read).symm
  constructor
  · exact fun eq => (redo_active r run).mp (fun x y z => (eq x y z).mp)
  rintro ⟨_,hit⟩ x y z
  exact ⟨redo_cover r run hit,no_new_entries F r ((copy_two F r).mp ⟨t,cp⟩) read⟩

#print axioms distinct_iff
#print axioms singleton_iff
#print axioms full_iff

end Survival
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
