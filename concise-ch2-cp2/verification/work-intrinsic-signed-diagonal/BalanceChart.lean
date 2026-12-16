import BalanceMeeting
import BalanceResponse

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionBalance
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)

open PhaseGrowth

/-- The starting product uses the label of the compact table itself. -/
def invDiag (v : Pt F) : F := Fld.inv (compactPoint v v).1

theorem diag_live (v : Pt F) : (compactPoint v v).1 ≠ 𝟘 :=
  mul_ne (mul_ne (read_diag_positive v) (read_diag_positive v)) (read_diag_positive v)

theorem diag_order (v : Pt F) : Cone (compactPoint v v).1 ∧ Cone ((compactPoint v v).1 + -𝟙) := by
  let c := 𝟙+h v v
  obtain ⟨z,hz⟩ := norm_witness v
  have hv : Cone (h v v) := ⟨z,hz⟩
  have pc : Cone c := cone_join cone_one hv
  change Cone (c*c*c) ∧ Cone (c*c*c + -𝟙)
  refine ⟨cone_prod (cone_prod pc pc) pc,?_⟩
  rw [show c*c*c + -𝟙 = h v v*(c*c+c+𝟙) by unfold c; fring]
  exact cone_prod hv (cone_join (cone_join (cone_prod pc pc) pc) cone_one)

theorem inv_data (v : Pt F) :
    Cone (invDiag v) ∧ Cone (𝟙 + -invDiag v) ∧ invDiag v ≠ 𝟘 ∧
      (compactPoint v v).1*invDiag v=𝟙 := by
  obtain ⟨pd,large⟩ := diag_order v
  have k : (compactPoint v v).1*invDiag v=𝟙 := mulI (diag_live v)
  refine ⟨cone_inv pd k,?_,?_,k⟩
  · apply cone_divide pd (diag_live v)
    rw [mulD,mul1,mul_neg,k]
    exact large
  intro z
  exact Fld.one_ne_zero (k.symm.trans (by rw [z,mul_zero]))

/-- At every finite resolution, a witness exists at every point. -/
theorem finite_table (v : Pt F) (j : Nat) :
    ∃ p : F, Cone p ∧ ∀ i, i ≤ j →
      Cone (p + -(limitsAt (invDiag v) i).2) ∧ Cone ((limitsAt (invDiag v) i).1 + -p) := by
  obtain ⟨hq,h,_⟩ := inv_data v
  exact finite_meeting hq h j

theorem chart_meet (uniq : Range.Unique (Entries (compactPoint (F:=F)))) (v : Pt F) (p : F) :
    Between (invDiag v) p ↔ Cone p ∧ (compactPoint v v).1*(p*p)=𝟙 := by
  obtain ⟨hq,small,nq,inv⟩ := inv_data v
  constructor
  · intro fit
    obtain ⟨cp,sq⟩ := meeting_root uniq hq small fit
    exact ⟨cp,by rw [sq,inv]⟩
  rintro ⟨cp,h⟩
  exact root_enclosed hq small nq cp (mul_cancel (diag_live v) (h.trans inv.symm))

theorem unique_normalizer (uniq : Range.Unique (Entries (compactPoint (F:=F)))) (v : Pt F)
    (first : Between (invDiag v) p) (second : Between (invDiag v) t) : p=t := by
  obtain ⟨hq,small,nq,_⟩ := inv_data v
  exact meeting_unique uniq hq small nq first second

#print axioms invDiag
#print axioms diag_live
#print axioms diag_order
#print axioms inv_data
#print axioms finite_table
#print axioms chart_meet
#print axioms unique_normalizer
end Concise.FieldModel.SectionBalance
