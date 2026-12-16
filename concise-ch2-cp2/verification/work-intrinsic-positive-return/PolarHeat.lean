import RowsEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PolarLift
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial Grid Origin Plus Times)
open PhaseGrowth FrameBridge Rows RowsGraph EventFrame
open Probes (Entries)
open ClaudeModel.CycleForms ClaudeModel.SixPhase

variable {F : Type} [Fld F] {a b c u t w z : F} {x y : Pt F}

open SectionBalance SectionLimit Temperature
open NativeIncidencePlane (Power)
variable {X : Type} {K : X → X → X → Prop} {P : X → X → Prop} {S : X → F → Prop}
variable {e f o l m n i j k v r p : X}

/-- For the diagonal D, a represented response at T = 1/3
    and a represented square root of 1/D determine one another. -/
theorem polar_heat_three (x : Pt F) :
    let d := (compactPoint x x).1
    (∃ w : F, Cone w ∧ d*d*d*(w*w)=𝟙) ↔
    ∃ p : F, Cone p ∧ p*p=invDiag x := by
  intro d
  obtain ⟨cq,_,_,inv⟩ := inv_data x
  have div : d*invDiag x=𝟙 := inv
  constructor
  · rintro ⟨w,cw,eq⟩
    refine ⟨d*w,cone_prod (diag_order x).1 cw,?_⟩
    apply mul_cancel (diag_live x)
    change d*(d*w*(d*w))=d*invDiag x
    exact (show d*(d*w*(d*w))=d*d*d*(w*w) by fring).trans (eq.trans div.symm)
  rintro ⟨p,cp,sq⟩
  refine ⟨p*invDiag x,cone_prod cp cq,?_⟩
  calc
    _ = d*d*d*(p*p)*(invDiag x*invDiag x) := by fring
    _ = (d*invDiag x)*(d*invDiag x)*(d*invDiag x) := by rw [sq]; fring
    _ = 𝟙 := by rw [div,mul1,mul1]

/-- No infinite-history hypothesis. Each represented norm can
    be tested using the temperature of one suitable diagonal. -/
theorem polar_heat_norm (F : Type) [Fld F] :
    (∀ x : Pt F, let d := (compactPoint x x).1
      ∃ w : F, Cone w ∧ d*d*d*(w*w)=𝟙) ↔
    ∀ w : F, Cone w → ∃ r : F, Cone r ∧ r*r=w := by
  constructor
  · intro temps w hw
    rcases Fld.dec w 𝟘 with zero|nw
    · exact ⟨𝟘,cone_zero,(zero_mul _).trans zero.symm⟩
    obtain ⟨x,a,ha,id⟩ := norm_probe hw nw
    obtain ⟨b,hb,sq⟩ := (polar_heat_three x).mp (temps x)
    refine ⟨a*b,cone_prod ha hb,?_⟩
    calc
      _ = a*a*(b*b) := by fring
      _ = w := by rw [id,sq,mulA,(inv_data x).2.2.2,mul1]
  intro roots x
  exact (polar_heat_three x).mpr (roots _ (inv_data x).1)

#print axioms polar_heat_three
#print axioms polar_heat_norm
end Concise.FieldModel.PolarLift
