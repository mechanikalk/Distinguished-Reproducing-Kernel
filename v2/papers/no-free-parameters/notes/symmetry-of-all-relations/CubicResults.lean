import CubicSelection
import CubicPoint
import CubicRectangle
import CubicIncidence
import NativePositivePressure

/-!
The same compact cubic operator algebra, two different point rules.
Use exactly the incidence predicates tested by the concise project.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CubicResults
open CompactCubicSections CompactCubicKernelLift CompactCubicEvaluationAdjoint
open CompactCubicCoherentSymbols CubicRay CubicSelection CubicRectangle
open Concise.NativeIncidenceDiagram
open scoped InnerProductSpace

abbrev Points (S : Operators → Prop) := {P // S P}
def Inc {S : Operators → Prop} (p q : Points S) : Prop := p.val.comp q.val = 0

def Chart (P : Operators) : Prop := Atom P ∧ P (kernelVector 0) ≠ 0

theorem in_chart {v : sectionSpace} (h : dot (kernelVector 0) v = 1) :
    v ≠ 0 ∧ Chart (proj v) := by
  have nz : v ≠ 0 := by
    rintro rfl
    simp [dot] at h
  refine ⟨nz,atom nz,?_⟩
  rw [ne_eq,vanishes nz,← inner_conj_symm]
  unfold dot at h
  rw [h,map_one]
  exact one_ne_zero

/-- A rectangle survives even after all directions orthogonal to the
origin are removed. The statement also covers the unrestricted space. -/
theorem rectangle_in {S : Operators → Prop} (keep : ∀ P, Chart P → S P) :
    Box (Inc (S := S)) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,cd,ac,ad,bc,bd⟩ := rectangle
  obtain ⟨na,pa⟩ := in_chart ha
  obtain ⟨nb,pb⟩ := in_chart hb
  obtain ⟨nc,pc⟩ := in_chart hc
  obtain ⟨nd,pd⟩ := in_chart hd
  exact ⟨⟨proj a,keep _ pa⟩,⟨proj b,keep _ pb⟩,⟨proj c,keep _ pc⟩,⟨proj d,keep _ pd⟩,
    fun h => distinct nb ab (congrArg Subtype.val h),
    fun h => distinct nd cd (congrArg Subtype.val h),
    (orthogonal na nc).mpr ac,(orthogonal nb nc).mpr bc,
    (orthogonal na nd).mpr ad,(orthogonal nb nd).mpr bd⟩

theorem all_fail (e f i : Points Atom) : ¬ LocalBook.Pressure Inc e f i :=
  fun g => g.no_box (rectangle_in fun _ h => h.1)

theorem chart_fails (e f i : Points Chart) : ¬ LocalBook.Pressure Inc e f i :=
  fun g => g.no_box (rectangle_in fun _ h => h)

theorem chart_empty_row :
    ∃ o : Points Chart, ∀ t, ¬ Inc o t := by
  have h0 := kernel_ne 0
  refine ⟨⟨site 0,atom h0,by unfold site; rw [fixes h0]; exact h0⟩,?_⟩
  rintro ⟨P,a,nz⟩ bad
  obtain ⟨v,hv,rfl⟩ := a.representative
  have pair := (orthogonal h0 hv).mp bad
  apply nz
  rw [vanishes hv,← inner_conj_symm,pair,map_zero]

theorem selected_inside {P : Operators} (s : Selected P) : Chart P := by
  obtain ⟨p,rfl⟩ := selected_iff.mp s
  refine ⟨s.1,?_⟩
  intro h
  have e : (site p).comp (site 0) = 0 := by
    apply LinearMap.ext
    intro u
    rw [LinearMap.comp_apply,show site 0 = proj (kernelVector 0) from rfl,
      apply_proj,map_smul,h,smul_zero]
    rfl
  have hz := (incidence p 0).mp e
  simp [KernelJetCarrier.overlap] at hz

theorem proper : Chart CubicPoint.P ∧ ¬ Selected CubicPoint.P := by
  obtain ⟨a,o,_⟩ := CubicPoint.obstruction
  refine ⟨⟨a,o⟩,?_⟩
  intro s
  obtain ⟨p,e⟩ := selected_iff.mp s
  have fixed : site p CubicPoint.v = CubicPoint.v := by
    rw [← e]
    exact fixes CubicPoint.v_ne
  exact CubicPoint.not_kernel p _ (fixed.symm.trans (apply_proj _ _))

def label (z : Vec) : Points Selected := ⟨site z,site_selected z⟩

theorem chart_equivalence : Function.Bijective label := by
  constructor
  · exact fun _ _ eq => site_injective (congrArg Subtype.val eq)
  · intro p
    obtain ⟨z,e⟩ := selected_iff.mp p.property
    exact ⟨z,Subtype.ext e.symm⟩

theorem selected_no_box : ¬ Box (Inc (S := Selected)) := by
  rintro ⟨a,b,c,d,ab,cd,ac,bc,ad,bd⟩
  obtain ⟨x,rfl⟩ := chart_equivalence.2 a
  obtain ⟨y,rfl⟩ := chart_equivalence.2 b
  obtain ⟨z,rfl⟩ := chart_equivalence.2 c
  obtain ⟨w,rfl⟩ := chart_equivalence.2 d
  rcases CubicIncidence.no_rectangle ((incidence x z).mp ac) ((incidence x w).mp ad)
    ((incidence y z).mp bc) ((incidence y w).mp bd) with h|h
  · exact ab (congrArg label h)
  · exact cd (congrArg label h)

theorem selected_fork : Fork (Inc (S := Selected)) := by
  obtain ⟨a,b,c,ne,h,k⟩ := CubicIncidence.fork
  exact ⟨label a,label b,label c,fun e => ne (chart_equivalence.1 e),
    (incidence a c).mpr h,(incidence b c).mpr k⟩

theorem selected_origin (t : Points Selected) : ¬ Inc (label 0) t := by
  obtain ⟨p,rfl⟩ := chart_equivalence.2 t
  exact fun h => CubicIncidence.empty_row p ((incidence 0 p).mp h)

#print axioms in_chart
#print axioms rectangle_in
#print axioms all_fail
#print axioms chart_fails
#print axioms chart_empty_row
#print axioms selected_inside
#print axioms proper
#print axioms chart_equivalence
#print axioms selected_no_box
#print axioms selected_fork
#print axioms selected_origin
end Drk.FPL.CubicResults
