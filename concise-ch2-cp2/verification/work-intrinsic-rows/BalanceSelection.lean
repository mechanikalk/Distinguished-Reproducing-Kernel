import BalanceProbe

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

open PhaseGrowth SectionGram

theorem fixed_readout (F : Type) [Fld F] :
    StableReturn (compactPoint (F:=F)) negPoint ↔
      ∀ v : Pt F, ∃ p : F, p†=p ∧ p*p=invDiag v := by
  refine (stable_iff F).trans ?_
  constructor
  · intro roots v
    obtain ⟨z,hz⟩ := (inv_data v).1
    obtain ⟨p,fp,sq⟩ := roots z
    exact ⟨p,fp,sq.trans hz⟩
  intro all z
  rcases Fld.dec z 𝟘 with e|nz
  · exact ⟨𝟘,cj0,by rw [e,zero_mul,zero_mul]⟩
  obtain ⟨v,a,ha,id⟩ := norm_probe (w:=z*z†) ⟨z,rfl⟩ (mul_ne nz (cj_ne nz))
  obtain ⟨p,fp,sq⟩ := all v
  have inv := (inv_data v).2.2.2
  refine ⟨a*p,by rw [cjM,cone_fixed ha,fp],?_⟩
  calc
    _ = a*a*(p*p) := by fring
    _ = _ := by rw [id,sq,mulA _ _ (invDiag v),inv,mul1]

/-- No phase, orientation, square root or field extension is given on
    the right. The response uses only the two compact sections. -/
theorem projection_selection (F : Type) [Fld F] :
    ComplexOverFixed F ↔ Reproducing F ∧
      ∀ x : Pt F,
        let d := (compactPoint x x).1
        let q := invDiag x
        ∃ (v : Pt F) (p : F), secGram d v v ≠ 𝟘 ∧
          secGram d (stepSum q v) (stepSum q v) ≠ 𝟘 ∧
          secGram d (stepShift q v) v = p*secGram d v v ∧
          secGram d (stepShift q (stepSum q v)) (stepSum q v) =
            p*secGram d (stepSum q v) (stepSum q v) := by
  refine (complex_iff F).trans ?_
  constructor
  · rintro ⟨st,rep⟩
    exact ⟨rep,fun v => (section_response_iff (cone_fixed (diag_order v).1)
      (inv_data v).2.2.2).mpr ((fixed_readout F).mp st v)⟩
  rintro ⟨rep,read⟩
  exact ⟨(fixed_readout F).mpr (fun v => (section_response_iff (cone_fixed (diag_order v).1)
    (inv_data v).2.2.2).mp (read v)),rep⟩

theorem balance_complex (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (rep : Reproducing F) (all : ∀ v : Pt F, ∃ p, Between (invDiag v) p) :
    ComplexOverFixed F := by
  apply (complex_iff F).mpr
  refine ⟨(stable_iff F).mpr ?_,rep⟩
  intro z
  obtain ⟨p,hp,sq⟩ := (table_balance_iff uniq).mp all (z*z†) ⟨z,rfl⟩
  exact ⟨p,cone_fixed hp,sq⟩

#print axioms fixed_readout
#print axioms projection_selection
#print axioms balance_complex
end Concise.FieldModel.SectionBalance
