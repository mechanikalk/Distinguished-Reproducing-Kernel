import FrameContact

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EventFrame
open Probes (Entries)
open SectionBalance SectionLimit CycleForms PhaseGrowth SectionGlue

variable {F : Type} [Fld F] {a b : F} {X U : Pt F} {d : Pt F → Pt F}

/-- A common multiplier acting on both inputs. No agreement between
    the new and old tables is required. Even allowing arbitrary new
    marks, the rerun recovers the original scale. -/
theorem pull_scale (all : ∀ X, d X=sm a X) :
    WholeComparison (Entries (fun X Y => compactPoint (d X) (d Y))) ↔ a*a†=𝟙 := by
  let T := Entries (fun X Y => compactPoint (d X) (d Y))
  have r := (ReflectionExamples.model_frame F).1
  have zero : d po=po := (all po).trans (pair_eq (mul_zero _) (mul_zero _))
  have read : ∀ X Y Z, T X Y Z ↔ Entries compactPoint (d X) (d Y) Z := fun _ _ _ => Iff.rfl
  constructor
  · intro again
    have na : a≠𝟘 := by
      intro bad
      obtain ⟨_,t⟩ := pull_marks r zero read again
      have kill : d pe=po := (all pe).trans (by rw [bad]; exact pair_eq (zero_mul _) (zero_mul _))
      have same : T pe pe pe := (read pe pe pe).mpr (by rw [kill]; exact r.1.1 po)
      exact pe_ne (t.spine.pin ((Temperature.ball_compact_unit t same).mp rfl))
    have onto (Y : Pt F) : ∃ X, d X=Y := by
      refine ⟨sm (Fld.inv a) Y,(all _).trans ?_⟩
      have h := (mulC _ _).trans (mulI na)
      exact pair_eq (inv_cancel h Y.1) (inv_cancel h Y.2)
    have old : compactPoint (d pe) (d pe)=compactPoint pe pe :=
      (pull_contact r zero onto read again).2.mpr rfl
    have eq : cu (𝟙+h (d pe) (d pe))=cu (𝟙+h (pe : Pt F) pe) := congrArg Prod.fst old
    have diag := add_cancel (fixed_cube (by rw [cjA,cj1,read_diag_fixed])
      (by rw [cjA,cj1,read_diag_fixed]) eq)
    rw [all,h_sm_left,h_sm_right,h_pe] at diag
    change a*(a†*𝟙)=𝟙 at diag
    rw [mul1] at diag
    exact diag
  intro norm
  apply (datum_full r.datum).congr
  intro X Y Z
  have eq : h (d X) (d Y) = h X Y := by rw [all,all,h_sm_left,h_sm_right,←mulA,norm,one_mul]
  change compactPoint X Y=Z ↔ compactPoint (d X) (d Y)=Z
  rw [(ray_tables eq).1]

/-- The mixed product is tested independently of ordinary return
    on the transported table. Neither a comparison nor a direction
    map is assumed to reproduce any previous label. -/
theorem pull_operator (d : Pt F → Pt F) :
    ((∀ v w z, compact (d v) (boost w z)=boost v (compact (d w) z)) ∧
      WholeComparison (Entries (fun X Y => compactPoint (d X) (d Y)))) ↔
      CycleForms.Compatible d := by
  constructor
  · rintro ⟨mixed,again⟩
    obtain ⟨a,sk,all⟩ := (shift_iff d).mp mixed
    have norm := (pull_scale all).mp again
    rw [sk,mul_neg] at norm
    exact (exact_iff d).mpr ⟨a,(neg_neg _).symm.trans (congrArg Neg.neg norm),sk,all⟩
  rintro ⟨mixed,keep⟩
  refine ⟨mixed,(datum_full (ReflectionExamples.model_frame F).1.datum).congr ?_⟩
  intro X Y Z
  change compactPoint X Y=Z ↔ compactPoint (d X) (d Y)=Z
  rw [keep]

/-- Recurrent membership is exactly the existence of a mixed map
    whose new table can undergo the original comparison procedure. -/
theorem pull_recurrent :
    Recurrent compactPoint negPoint po X U ↔ X≠po ∧
      ∃ d : Pt F → Pt F, U=d X ∧ (∀ v w z, compact (d v) (boost w z)=boost v (compact (d w) z)) ∧
        WholeComparison (Entries (fun Y Z => compactPoint (d Y) (d Z))) := by
  refine compatible_cell.trans (and_congr Iff.rfl (exists_congr fun d => ?_))
  exact ⟨fun h => ⟨h.2,(pull_operator d).mpr h.1⟩,fun h => ⟨(pull_operator d).mp h.2,h.1⟩⟩

/-- An arbitrary unmarked rerun cannot collapse the first mark.
    Testing the mixed product there in just the spatial block is
    equivalent to recurrence at that mark. -/
theorem pull_probe (zero : d po=po) (onto : ∀ Y, ∃ X, d X=Y)
    (again : WholeComparison (Entries (fun X Y => compactPoint (d X) (d Y)))) :
    Recurrent compactPoint negPoint po pe (d pe) ↔
      (compact (d pe) (boost pe (𝟘,pe))).2 = (boost pe (compact (d pe) (𝟘,pe))).2 := by
  let T := Entries (fun X Y => compactPoint (d X) (d Y))
  have r := (ReflectionExamples.model_frame F).1
  have read : ∀ X Y Z, T X Y Z ↔ Entries compactPoint (d X) (d Y) Z := fun _ _ _ => Iff.rfl
  have old : compactPoint (d pe) (d pe)=compactPoint pe pe :=
    (pull_contact r zero onto read again).2.mpr rfl
  have live : d pe≠po := by
    intro bad
    rw [bad] at old
    have unit : Entries compactPoint (pe : Pt F) pe pe := old.symm.trans (constant_row po)
    exact pe_ne (r.spine.pin ((Temperature.ball_compact_unit r unit).mp rfl))
  exact recurrent_diagonal.trans ((Iff.intro And.left (fun h => ⟨h,old⟩)).trans
    (candidate_iff_self pe_ne live))

/-- No mixed law is required for the whole map. Only the chosen
    image of the unit has to be a candidate. The re-run comparison
    may be presented with entirely different marks. -/
theorem pull_at_mark :
    Recurrent compactPoint negPoint po pe U ↔
      Candidate compactPoint negPoint po pe U ∧ ∃ d : Pt F → Pt F,
        d pe=U ∧ d po=po ∧ (∀ Y, ∃ X, d X=Y) ∧
        WholeComparison (Entries (fun X Y => compactPoint (d X) (d Y))) := by
  constructor
  · intro cell
    obtain ⟨d,eq,_,onto,_,keep,mixed,_⟩ := full_transport
      (M:=Recurrent (compactPoint (F:=F)) negPoint po) (fun _ _ => (recurrent_fixed _ _).mp) cell
    obtain ⟨a,_,all⟩ := (shift_iff d).mp mixed
    exact ⟨(recurrent_diagonal.mp cell).1,d,eq,(all po).trans (pair_eq (mul_zero _) (mul_zero _)),
      onto,((pull_operator d).mpr ⟨mixed,fun X Y => (keep X Y).1⟩).2⟩
  rintro ⟨cand,d,rfl,zero,onto,again⟩
  exact (pull_probe zero onto again).mpr ((candidate_iff_self pe_ne cand.2.1).mp cand)

/-- Starting from any surviving cell, the local probe can be
    realized on one axis. Conversely even this one contact gives
    a global operator. The extending map may differ away from pe. -/
theorem pull_exists (F : Type) [Fld F] :
    (∃ X U : Pt F, Recurrent compactPoint negPoint po X U) ↔
      ∃ d : Pt F → Pt F, d po=po ∧ (∀ Y, ∃ X, d X=Y) ∧
        WholeComparison (Entries (fun X Y => compactPoint (d X) (d Y))) ∧
        (compact (d pe) (boost pe (𝟘,pe))).2 = (boost pe (compact (d pe) (𝟘,pe))).2 := by
  constructor
  · rintro ⟨X,U,cell⟩
    obtain ⟨_,a,sq,sk,_⟩ := recurrent_read.mp cell
    have mark : Recurrent compactPoint negPoint po pe (sm a pe) :=
      recurrent_read.mpr ⟨pe_ne,a,sq,sk,rfl⟩
    obtain ⟨_,d,eq,zero,onto,again⟩ := pull_at_mark.mp mark
    exact ⟨d,zero,onto,again,(pull_probe zero onto again).mp (eq.symm ▸ mark)⟩
  rintro ⟨d,zero,onto,again,test⟩
  exact ⟨pe,_,(pull_probe zero onto again).mpr test⟩

#print axioms pull_scale
#print axioms pull_operator
#print axioms pull_recurrent
#print axioms pull_probe
#print axioms pull_at_mark
#print axioms pull_exists
end Concise.FieldModel.EventFrame
