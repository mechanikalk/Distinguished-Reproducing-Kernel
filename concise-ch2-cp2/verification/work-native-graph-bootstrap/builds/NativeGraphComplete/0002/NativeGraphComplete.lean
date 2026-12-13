import NativeGraphReversal

/-! Characterize the exact set of measurements of the full datum. Detect incidence inside the table and compare to the drawn graphs there. -/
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

def PresentedReading (A : X → X → X → Prop) (e f o : X) :=
  TableOne A e ∧ TableCentre A o ∧ FactorGeometry (Detected A) e f o ∧
    RowGraph (Detected A) e f o A

def CompleteReading (A : X → X → X → Prop) (e f o : X) :=
  PresentedReading A e f o ∧ ReversibleReading A

theorem reading_partners (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (r : ReversibleReading A) :
    Partners (GraphKernel A true) (GraphKernel A false) e f o :=
  regenerate h.spine h.anchor ((reversal_scalar h vA).mp r)
    (graph_kernel h vA true) (graph_kernel h vA false)

theorem reading_complete (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (r : ReversibleReading A) : CompleteReading A e f o := by
  have p := antipode_decoder h vA
  have s := start_equiv ((reversal_start h vA).mp r) (fun x y => (detected_exact h vA x y).symm)
  have g := factor_geometry s
  have eq (x y q t : X) : RowMeasure (Detected A) e f o x y q t ↔ RowMeasure Q e f o x y q t :=
    (g.arithmetic.compact x y q t).trans (((detected_exact h vA).metric e true x y q t).trans
      (h.arithmetic.compact x y q t).symm)
  refine ⟨⟨(p.unit e).mpr rfl,(p.zero o).mpr rfl,g,?_⟩,r⟩
  exact vA.imp
    (fun v x y z => (v x y z).trans (exists_congr fun _ => (eq x y z _).symm))
    (fun v x y z => (v x y z).trans (exists_congr fun _ => (eq x y _ z).symm))

theorem reading_measures (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (r : ReversibleReading A) (k : Agree K (GraphKernel A true)) : Measures A K := by
  have g : Reconstructs Q e f o K := direct_dual.mpr ⟨(reversal_start h vA).mp r,
    fun x y z => (k x y z).trans (graph_kernel h vA true x y z)⟩
  exact g.measures.mpr vA

theorem measured_complete (m : Measures A K) :
    ∃ e f o, CompleteReading A e f o ∧ Agree K (GraphKernel A true) := by
  obtain ⟨e,f,o,p,v⟩ := m.2.1.decode m.1
  have h := factor_geometry p.2.start
  have r := (reversal_start h v).mpr p.2.start
  exact ⟨e,f,o,reading_complete h v r,measure_unique m
    (reading_measures h v r (fun _ _ _ => Iff.rfl))⟩

theorem complete_iff :
    Measures A K ↔ ∃ e f o, CompleteReading A e f o ∧ Agree K (GraphKernel A true) :=
  ⟨measured_complete,fun ⟨_,_,_,⟨⟨_,_,g,v⟩,r⟩,k⟩ => reading_measures g v r k⟩

theorem reversal_iff_measured (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    ReversibleReading A ↔ ∃ K, Measures A K :=
  ⟨fun r => ⟨_,reading_measures h vA r (fun _ _ _ => Iff.rfl)⟩,
    fun ⟨_,m⟩ => let ⟨_,_,_,d,_⟩ := measured_complete m; d.2⟩

#print axioms PresentedReading
#print axioms CompleteReading
#print axioms reading_partners
#print axioms reading_complete
#print axioms reading_measures
#print axioms measured_complete
#print axioms complete_iff
#print axioms reversal_iff_measured
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
