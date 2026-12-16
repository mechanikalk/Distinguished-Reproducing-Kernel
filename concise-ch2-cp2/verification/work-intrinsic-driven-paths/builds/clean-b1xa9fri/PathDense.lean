import ActionEntry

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

namespace Driven
open ActionFrame
open SymReturn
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


/- Actual samples are supplied once, in arbitrary order. The test
   for an adequate sample reduces to a natural-number inequality,
   so mere existence at each precision suffices for reindexing. -/
theorem dense_full (h : Three Q e f i) (sw : Sweep Q e) (C : Nat → GaussianCode) (V : Nat → X)
    (samples : ∀ n, PointEncoded Q e f i (C n) (V n))
    (dense : ∀ u : Fr, Probes.inside u → ∀ n, ∃ k, NativeIncidenceDiagram.PointNear Q e f u.code (C k) n) :
    Basis.Full Q e f i := by
  apply (interval_iff h sw).mpr
  intro A bounds fast
  let good := fun n k : Nat => NativeIncidenceDiagram.PointNear Q e f (A n).code (C k) n
  let test (n k : Nat) : Decidable (good n k) :=
    decidable_of_iff _ (Flow.Bounds.near_iff h (A n).code (C k) n).symm
  let pick := fun n => search_index (good n) (test n) (dense (A n) (bounds n) n)
  exact Probes.near_real h sw fast (D:=fun n => C (pick n).val) (V:=fun n => V (pick n).val)
    (fun n => (pick n).property) (fun n => samples _)

/- A printer need not follow a prescribed schedule. The incidences
   defining Near at successor marks suffice for the density test. -/
theorem dense_printer_full (h : Three Q e f i) (sw : Sweep Q e)
    (pr : Flow.Printed Q e i U) (live : Basis.Live Q e U)
    (dense : ∀ u : Fr, Probes.inside u →
      ∀ z, PointEncoded Q e f i u.code z → ∀ j m, Mark Q e j → Projective.plus Q e j e m →
      ∃ k x, Mark Q e k ∧ U k x ∧ Flow.Near Q e z x m) :
    Basis.Full Q e f i := by
  have basic := (Basis.intrinsic_iff.mpr h).basic
  obtain ⟨C,ind⟩ := Basis.stream_of_trace basic pr
  obtain ⟨V,disp⟩ := (Basis.live_iff basic).mp live
  apply dense_full h sw C V ((Basis.displays_iff basic ind).mp disp)
  intro u hu n
  obtain ⟨z,hz⟩ := encode h u.code
  obtain ⟨m,nm⟩ := basic.number n.succ
  obtain ⟨j,nj,step⟩ := (show ∃ j, Numeral Q e f n j ∧ Plus Q e f j e m from nm)
  obtain ⟨k,x,mk,ux,near⟩ := dense u hu z hz j m
    ((Basis.mark_iff_numeral basic j).mpr ⟨n,nj⟩) ((basic.panel.plus_iff _ _ _).mpr step)
  obtain ⟨b,nb⟩ := (Basis.mark_iff_numeral basic k).mp mk
  exact ⟨b,(Flow.near_iff h hz ((ind nb x).mp ux) nm).mpr near⟩

#print axioms dense_full
#print axioms dense_printer_full
end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
