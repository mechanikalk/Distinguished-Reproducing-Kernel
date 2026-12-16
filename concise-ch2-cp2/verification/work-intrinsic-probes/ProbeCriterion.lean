import ProbeTable
import ProbeMirror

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

namespace Probes
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

def Tested (F : X → X → X) :=
  ∃ e f o i, let K := Entries F
    let P := Links K
    OrbitSource K e f o ∧ HasReturn P K e f o ∧
    OneReading P e f o (RowQuadrance P e f o) ∧ Restore (meaning P e f i) 1

theorem intrinsic_criterion (F : X → X → X) :
    Tested F ↔ Flow.ClosedTable (Entries F) ∧ WholeComparison (Entries F) := by
  apply Iff.trans _ (function_criterion F).symm
  constructor
  · rintro ⟨e,f,o,i,src,ret,probe,grid⟩
    exact ⟨e,f,o,i,src,ret,(twin_quadrance_iff src grid).mpr probe,grid⟩
  rintro ⟨e,f,o,i,src,ret,twin,grid⟩
  exact ⟨e,f,o,i,src,ret,(twin_quadrance_iff src grid).mp twin,grid⟩

theorem tested_iff (F : X → X → X) :
    Tested F ↔ WholeComparison (Entries F) ∧ ∃ Q e f i, RealizesKernel Q e f i (Entries F) :=
  (intrinsic_criterion F).trans (read_iff (entries_read F))

theorem recovered_pair {F : X → X → X} (a : Tested F) :
    let K := Entries F
    let P := Links K
    ∃ e f i, Basis.Full P e f i ∧
      (∀ x y z, F x y=z ↔ CrossDual P e f true x y z) ∧
      (∀ sign, Flow.ClosedTable (CrossDual P e f sign) ∧
        (WholeComparison (CrossDual P e f sign) ↔ sign=true)) ∧
      (∀ x y z, (CrossAdd P e f x y z ↔ Plus P e f x y z) ∧
        (CrossMul P e f x y z ↔ Times P e f x y z)) ∧
      (∀ sign x y z,
        (CrossQuadrance P e f sign x y z ↔ NativeIncidenceDiagram.Quadrance P e f sign x y z) ∧
        (CrossSpread P e f sign x y z ↔ NativeIncidenceDiagram.Spread P e f sign x y z)) := by
  obtain ⟨e,f,i,b,g⟩ := cross_compact_iff.mp ((intrinsic_criterion F).mp a)
  have h := b.intrinsic.inputs
  have sw := full_sweep b
  exact ⟨e,f,i,b,g,fun s => ⟨(cross_signed b s).1,(cross_signed b s).2.2.2⟩,
    fun _ _ _ => ⟨cross_add_iff h sw,cross_mul_iff h sw⟩,
    fun _ _ _ _ => ⟨cross_quadrance_iff h sw,cross_spread_iff h sw⟩⟩

theorem tested_wlpo {F : X → X → X} (a : Tested F) (v : Nat → Bool) :
    (∀ n, v n=false) ∨ ¬ (∀ n, v n=false) := by
  obtain ⟨w,_,_,_,_,g⟩ := (tested_iff F).mp a
  exact realization_wlpo w g v

#print axioms Tested
#print axioms intrinsic_criterion
#print axioms tested_iff
#print axioms recovered_pair
#print axioms tested_wlpo
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
