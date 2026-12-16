import DesignMove
import DesignMoment
import ExtendEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.Design
open Fld
variable {F : Type} [Fld F]

open Concise.FieldModel
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)

/- The summands use the two actual labels of the affine comparison table.
   The right side recovers the complete label, including its zero component. -/
def AverageLaw (G : Pt F → Pt F → Pt F) (A : (Pt F → F) → F) :=
  ∀ x y, G x y = (A (fun z => (G x z).1 * (G z y).1), 𝟘)

theorem chart_iff {A : (Pt F → F) → F} (p : Positive A) :
    AverageLaw compactPoint A ↔ ChartReproduces (fun f => A (fun z => f (up z))) := by
  have v (x y : Pt F) : A (fun z => kk (up x) (up z) * kk (up z) (up y)) =
      A (fun z => (compactPoint x z).1 * (compactPoint z y).1) := by
    apply respects p
    intro z
    rw [kk_up,kk_up]
    rfl
  constructor
  · intro law x y
    exact (v x y).trans ((congrArg Prod.fst (law x y)).symm.trans (kk_up x y).symm)
  intro rep x y
  exact congrArg (fun t : F => (t,(𝟘 : F)))
    ((kk_up x y).symm.trans ((rep x y).symm.trans (v x y)))

theorem positive_table {j : F} (hj : j*j = -𝟙) (hc : j† = -j) :
    Positive (average j) ∧ AverageLaw compactPoint (average j) :=
  ⟨positive _, (chart_iff (positive j)).mpr (fun x y => reproduce hj hc (up x) (up y))⟩

theorem of_loop (x : Pt F)
    (loop : compactPoint (compactPoint x pe) (compactPoint pe x) = po) :
    ∃ A : (Pt F → F) → F, Positive A ∧ AverageLaw compactPoint A ∧
      ∀ u v, A (fun z => kk u (up z) * kk (up z) v) = kk u v := by
  have r := (ReflectionExamples.model_frame F).1
  obtain ⟨j,hj,hc⟩ := (RankTest.model_centre F).mp ((RankTest.centre_loop _ r).mpr ⟨x,loop⟩)
  exact ⟨_,(positive_table hj hc).1,(positive_table hj hc).2,reproduce hj hc⟩

theorem of_readout {U : Pt F → Pt F → Prop} (read : RankTest.Readout compactPoint pe po U) :
    ∃ A : (Pt F → F) → F, Positive A ∧ AverageLaw compactPoint A := by
  obtain ⟨x,l,_⟩ := read.1
  obtain ⟨A,p,h,_⟩ := of_loop x l
  exact ⟨A,p,h⟩

theorem forced_asymmetry {A : (Pt F → F) → F} (p : Positive A) (law : AverageLaw compactPoint A) :
    (∃ x y : Pt F, compactPoint x y ≠ compactPoint y x) ∧
    ∃ i w, RankTest.PlaneAt (Links (Entries (compactPoint (F:=F)))) pe pf po i w := by
  have a := (RankTest.model_asymmetry F).mpr (moved_scalar (on_projective p) ((chart_iff p).mp law))
  exact ⟨a,(RankTest.asymmetric_iff _ (ReflectionExamples.model_frame F).1).mp a⟩

#print axioms AverageLaw
#print axioms chart_iff
#print axioms positive_table
#print axioms of_loop
#print axioms of_readout
#print axioms forced_asymmetry
end Concise.ClaudeModel.Design
