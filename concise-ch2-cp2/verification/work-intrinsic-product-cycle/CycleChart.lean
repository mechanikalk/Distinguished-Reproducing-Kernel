import CycleFinite

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open SymReturn ActionFrame
open Driven EdgeTest Common
open Temperature Release
open ClaudeModel.CycleForms
variable {F : Type} [Fld F]

/-- The field interface constrains inversion only away from zero.
    This extension always sends the zero denominator to zero. -/
def chartInv (z : F) := z * Fld.inv z * Fld.inv z

theorem chartInv_zero : chartInv (𝟘 : F) = 𝟘 := by
  unfold chartInv
  rw [zero_mul,zero_mul]

theorem chartInv_nonzero {z : F} (nz : z ≠ 𝟘) : chartInv z = Fld.inv z := by
  unfold chartInv
  rw [mulI nz,one_mul]

theorem chart_compact (F : Type) [Fld F] :
    Agree (Dual (Q : Pt F → Pt F → Prop) pe true)
      (Entries (fun x y => (kk (up x) (up y),𝟘))) := by
  intro x y z
  change _ ↔ (kk (up x) (up y),𝟘) = z
  rw [kk_up]
  exact compact_graph F x y z

/-- The negative homogeneous cubic is the denominator of the returned
    negative label. -/
theorem chart_denominator (x y : Pt F) :
    ∃ a, Projective.form Q pe false x y a ∧ Cube Q pe a (kkMinus (up x) (up y),𝟘) := by
  have p := (model_tests F).1.geometry.spine
  have pair : Projective.pairing Q pe x y (h x y,𝟘) :=
    pair_grid p (model_grid x.1 x.2) (model_grid y.1 y.2) (model_adjoint _) (model_adjoint _)
      (model_times _ _) (model_times _ _) (model_plus _ _)
  let a := hhMinus (up x) (up y)
  have cancel : h x y + a = 𝟙 := by
    unfold a
    fring [h,hhMinus,up]
  have shift := (model_plus_iff (h x y) a pe).mpr (pair_eq cancel.symm rfl)
  have mul := p.incidence.projective_times p.moves
  exact ⟨(a,𝟘),⟨_,pair,(p.incidence.projective_plus p.moves _ _ _).mpr shift⟩,
    _,(mul _ _ _).mpr (model_times a a),(mul _ _ _).mpr (model_times (a*a) a)⟩

/-- All points in the chart, including poles, agree with the reciprocal
    convention in Seed.Dual. -/
theorem chart_negative (F : Type) [Fld F] :
    Agree (Dual (Q : Pt F → Pt F → Prop) pe false)
      (Entries (fun x y => (chartInv (kkMinus (up x) (up y)),𝟘))) := by
  have g := model_tests F
  have p := g.1.geometry.spine
  have anchor := g.1.geometry.anchor
  intro x y z
  let d := kkMinus (up x) (up y)
  obtain ⟨a,form,cube⟩ := chart_denominator x y
  have valid : Dual Q pe false x y (chartInv d,𝟘) := by
    refine ⟨a,form,(d,𝟘),cube,?_⟩
    change (Origin Q (d,𝟘) ∧ Origin Q (chartInv d,𝟘)) ∨ Projective.inverse Q pe (d,𝟘) (chartInv d,𝟘)
    rcases Fld.dec d 𝟘 with zero|nz
    · rw [zero,chartInv_zero]
      exact .inl ⟨p.origin,p.origin⟩
    rw [chartInv_nonzero nz]
    exact .inr ((p.incidence.projective_times p.moves _ _ _).mpr
      ((model_times_iff d (Fld.inv d) pe).mpr (pair_eq (mulI nz).symm rfl)))
  obtain ⟨_,_,_,unique⟩ := dual_value p anchor (dilation_order p anchor g.2) false x y
  exact ⟨fun k => (unique _ valid).trans (unique _ k).symm,fun eq =>
    (show (chartInv d,𝟘) = z from eq) ▸ valid⟩

theorem chart_partners (F : Type) [Fld F] :
    Partners (Entries (fun x y : Pt F => (kk (up x) (up y),𝟘)))
      (Entries (fun x y => (chartInv (kkMinus (up x) (up y)),𝟘))) pe pf po := by
  let K := Entries (fun x y : Pt F => (kk (up x) (up y),𝟘))
  have d := model_tests F
  have g : Reconstructs (Q : Pt F → Pt F → Prop) pe pf po K :=
    direct_dual.mpr ⟨dual_tests_start.mp d,fun x y z => (chart_compact F x y z).symm⟩
  obtain ⟨eq,k,_⟩ := g.both
  have datum : Datum K pe pf po :=
    dual_tests_datum.mpr ⟨move_tests d eq,fun x y z => (k x y z).trans (eq.dual pe true x y z)⟩
  obtain ⟨p,anc,ab,val⟩ := datum_iff.mp datum
  exact partners_iff.mpr ⟨p,anc,ab,val,fun x y z =>
    (chart_negative F x y z).symm.trans (eq.dual pe false x y z)⟩

/-- At the pair (-e,e), the raw negative cubic gives the compact
    diagonal at e. That number is strictly above one, so returning it
    in place of its reciprocal would contradict the table. -/
theorem raw_negative_obstruction (F : Type) [Fld F] :
    ¬ Agree (Dual (Q : Pt F → Pt F → Prop) pe false)
      (Entries (fun x y => (kkMinus (up x) (up y),𝟘))) := by
  intro raw
  have g := model_tests F
  have p := g.1.geometry.spine
  have anc := g.1.geometry.anchor
  have ab : Abelian (Q : Pt F → Pt F → Prop) pe pf := dilation_order p anc g.2
  let t := kk (up (pe : Pt F)) (up pe)
  have same : kkMinus (up ((-𝟙,𝟘) : Pt F)) (up pe) = t := by
    unfold t kkMinus kk
    apply congrArg cu
    fring [hhMinus,hh,up,pe]
  have inv : chartInv t = t := by
    have h0 := (raw (-𝟙,𝟘) pe (t,𝟘)).mpr (pair_eq same rfl)
    have h1 := (chart_negative F _ _ _).mp h0
    change (chartInv (kkMinus (up (-𝟙,𝟘)) (up pe)),𝟘) = (t,𝟘) at h1
    rw [same] at h1
    exact congrArg Prod.fst h1
  have diag : Dual Q pe true pe pe (t,𝟘) := (chart_compact F _ _ _).mpr rfl
  have re : Radial (Q : Pt F → Pt F → Prop) pe pe := .inl rfl
  obtain ⟨d,c,out,step,ed,cd,sd⟩ := Growth.cube_above p anc ab (p.unit_pair re)
  have eq := compact_single p out diag
  subst d
  have nt : t ≠ 𝟘 := by
    intro ht
    have hz : Origin Q (t,𝟘) := (pair_eq ht rfl).symm ▸ p.origin
    exact above_unit p ed hz
  have tt : t*t = 𝟙 := by
    rw [chartInv_nonzero nt] at inv
    exact (congrArg (fun z => t*z) inv.symm).trans (mulI nt)
  have sq := (model_times_iff t t pe).mpr (pair_eq tt.symm rfl)
  have de := norm_mul p (unit_central ab) sd (p.unit_right (model_axis t)) sq ed
  have ec := norm_antisymm p (show NormBelow Q pe pf pe c from ⟨pe,unit_square p,step⟩)
    (norm_trans p anc cd de)
  exact (norm_strict p step).mpr p.unit ec

#print axioms chartInv
#print axioms chartInv_zero
#print axioms chartInv_nonzero
#print axioms chart_compact
#print axioms chart_denominator
#print axioms chart_negative
#print axioms chart_partners
#print axioms raw_negative_obstruction
end Concise.FieldModel
