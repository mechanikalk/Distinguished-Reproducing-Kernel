import NativeAntipodeDual

/-! Test the directed projective form recovered from a single graph for an argument-reversing relabelling. No product or partner is supplied to this test. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def DirectedReading (A : X → X → X → Prop) :=
  ReadAntipode A (fun P b => Projective.form P b true)

def ReversibleReading (A : X → X → X → Prop) :=
  Exchangeable (DirectedReading A)

def GraphProduct (A : X → X → X → Prop) := ReadAntipode A Projective.times

def GraphKernel (A : X → X → X → Prop) (s : Bool) :=
  ReadAntipode A (fun P b => Dual P b s)

variable (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
include h vA

theorem directed_reading : Agree (DirectedReading A) (DrawFactor Q e f o) :=
  raw_read h vA _ _ ((detected_exact h vA).form e true) (drawn_form h.spine)

theorem graph_kernel (s : Bool) : Agree (GraphKernel A s) (Dual Q e s) :=
  raw_read h vA _ _ ((detected_exact h vA).dual e s) (fun _ _ _ => Iff.rfl)

theorem graph_product : Agree (GraphProduct A) (Times Q e f) :=
  fun x y z => ((antipode_decoder h vA).times x y z).trans (h.arithmetic.times x y z)

theorem reversal_start : ReversibleReading A ↔ Start Q e f o :=
  (exchangeable_agree (directed_reading h vA)).trans
    ⟨fun d => geometry_flip.mp ⟨h,d⟩,fun s => (geometry_flip.mpr s).2⟩

theorem reversal_scalar : ReversibleReading A ↔ Abelian Q e f := by
  have p := h.spine
  refine (reversal_start h vA).trans ?_
  constructor
  · exact fun s => (central_iff p).mp ((commute_iff p).mp s.2.1)
  intro c
  obtain ⟨_,_,z,_,add,hit⟩ := h.anchor
  exact ⟨weak_sketch_iff.mpr p,(commute_iff p).mpr ((central_iff p).mpr c),
    (contact_iff p).mpr ⟨_,_,z,add,hit⟩⟩

theorem reversal_product : ReversibleReading A ↔ SymmetricLabels (GraphProduct A) := by
  have g := graph_product h vA
  refine (reversal_scalar h vA).trans ?_
  exact ⟨fun c _ _ _ t => (g _ _ _).mpr (c ((g _ _ _).mp t)),
    fun c _ _ _ t => (g _ _ _).mp (c _ _ _ ((g _ _ _).mpr t))⟩

#print axioms DirectedReading
#print axioms ReversibleReading
#print axioms GraphProduct
#print axioms GraphKernel
#print axioms directed_reading
#print axioms graph_kernel
#print axioms graph_product
#print axioms reversal_start
#print axioms reversal_scalar
#print axioms reversal_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
