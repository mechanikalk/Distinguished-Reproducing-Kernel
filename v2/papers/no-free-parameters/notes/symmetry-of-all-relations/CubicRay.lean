import CubicGenerated

/-!
Primitive orthogonal projections in the algebra spanned by the actual
kernel dyads. The metric is the one derived from the compact cubic.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CubicRay

open CompactCubicSections CompactCubicKernelLift CompactCubicEvaluationAdjoint
open CompactCubicCoherentSymbols CubicGenerated
open scoped InnerProductSpace

structure Atom (P : Operators) : Prop where
  mem : P ∈ generated
  nz : P ≠ 0
  idem : IsIdempotentElem P
  sym : (featureOperator P).adjoint = featureOperator P
  minimal : ∀ A : Operators, IsIdempotentElem A → P.comp A = A → A.comp P = A → A = 0 ∨ A = P

def gram (v : sectionSpace) : ℂ := inner ℂ (carrierFeature v) (carrierFeature v)
def proj (v : sectionSpace) : Operators := (gram v)⁻¹ • rankOne v v

variable {v u : sectionSpace}

theorem gram_ne (hv : v ≠ 0) : gram v ≠ 0 :=
  inner_self_ne_zero.mpr (fun h => hv (carrierFeature.injective (h.trans (map_zero _).symm)))

theorem apply_proj (v u : sectionSpace) :
    proj v u = ((gram v)⁻¹ * inner ℂ (carrierFeature v) (carrierFeature u)) • v := by
  change (gram v)⁻¹ • (inner ℂ (carrierFeature v) (carrierFeature u) • v) = _
  rw [mul_smul]

theorem fixes (hv : v ≠ 0) : proj v v = v := by
  rw [apply_proj]
  change ((gram v)⁻¹ * gram v) • v = v
  rw [inv_mul_cancel₀ (gram_ne hv),one_smul]

theorem ne_zero (hv : v ≠ 0) : proj v ≠ 0 := by
  intro eq
  exact hv ((fixes hv).symm.trans (by rw [eq]; rfl))

theorem idem (hv : v ≠ 0) : IsIdempotentElem (proj v) := by
  change (proj v).comp (proj v) = proj v
  apply LinearMap.ext
  intro u
  rw [LinearMap.comp_apply,apply_proj v u,map_smul,fixes hv]

theorem scalar_corner (v : sectionSpace) (A : Operators) :
    ∃ c : ℂ, (proj v).comp (A.comp (proj v)) = c • proj v := by
  refine ⟨(gram v)⁻¹ * inner ℂ (carrierFeature v) (carrierFeature (A v)),?_⟩
  apply LinearMap.ext
  intro u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.smul_apply,apply_proj v u,
    map_smul,map_smul,apply_proj v (A v),smul_smul,smul_smul,mul_comm]

theorem primitive (hv : v ≠ 0) (A : Operators) (sq : IsIdempotentElem A)
    (left : (proj v).comp A = A) (right : A.comp (proj v) = A) :
    A = 0 ∨ A = proj v := by
  obtain ⟨c,h⟩ := scalar_corner v A
  rw [right,left] at h
  have ht : A v = c • v := by rw [h,LinearMap.smul_apply,fixes hv]
  have same : A (A v) = A v := congrArg (fun B : Operators => B v) (show A.comp A = A from sq)
  rw [ht,map_smul,ht,smul_smul] at same
  have eq : c*c = c := (smul_left_injective ℂ hv) same
  rcases mul_eq_zero.mp (show (c-1)*c = 0 by rw [sub_mul,eq,one_mul,sub_self]) with ec|ec
  · right
    rw [h,sub_eq_zero.mp ec,one_smul]
  · left
    rw [h,ec,zero_smul]

theorem feature_apply (v : sectionSpace) (u : EuclideanSpace ℂ (Fin 10)) :
    featureOperator (proj v) u =
      ((gram v)⁻¹ * inner ℂ (carrierFeature v) u) • carrierFeature v := by
  change carrierFeature (proj v (carrierFeature.symm u)) = _
  rw [apply_proj,map_smul,LinearEquiv.apply_symm_apply]

theorem self_adjoint (v : sectionSpace) :
    (featureOperator (proj v)).adjoint = featureOperator (proj v) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro t
  rw [ContinuousLinearMap.adjoint_inner_right,feature_apply,feature_apply,
    inner_smul_left,inner_smul_right,map_mul,map_inv₀,inner_conj_symm]
  have fixGram : (starRingEnd ℂ) (gram v) = gram v := inner_conj_symm _ _
  rw [fixGram]
  ring

theorem atom (hv : v ≠ 0) : Atom (proj v) :=
  ⟨all_mem _,ne_zero hv,idem hv,self_adjoint v,primitive hv⟩

/-- Conversely a single nonzero vector fixed by an atom determines it. -/
theorem Atom.fixed {P : Operators} (a : Atom P) (hv : v ≠ 0) (h : P v = v) :
    proj v = P := by
  have left : P.comp (proj v) = proj v := by
    ext1 u
    rw [LinearMap.comp_apply,apply_proj,map_smul,h]
  have action (u : sectionSpace) :
      featureOperator P (carrierFeature u) = carrierFeature (P u) := by
    change carrierFeature (P (carrierFeature.symm (carrierFeature u))) = _
    rw [LinearEquiv.symm_apply_apply]
  have right : (proj v).comp P = proj v := by
    ext1 u
    rw [LinearMap.comp_apply,apply_proj,apply_proj,← action u,
        ← ContinuousLinearMap.adjoint_inner_left,a.sym,action,h]
  exact (a.minimal _ (CubicRay.idem hv) left right).resolve_left (ne_zero hv)

theorem Atom.representative {P : Operators} (a : Atom P) : ∃ v, v ≠ 0 ∧ proj v = P := by
  have ex : ∃ t, P t ≠ 0 := by
    by_contra! z
    exact a.nz (LinearMap.ext z)
  obtain ⟨t,ht⟩ := ex
  exact ⟨P t,ht,a.fixed ht (congrArg (fun B : Operators => B t) (show P.comp P = P from a.idem))⟩

theorem distinct (hu : u ≠ 0) (h : ∀ c : ℂ, u ≠ c • v) : proj v ≠ proj u := by
  intro eq
  exact h _ ((fixes hu).symm.trans (by rw [← eq]; exact apply_proj _ _))

theorem vanishes (hv : v ≠ 0) (u : sectionSpace) :
    proj v u = 0 ↔ inner ℂ (carrierFeature v) (carrierFeature u) = 0 := by
  rw [apply_proj,smul_eq_zero,or_iff_left hv,mul_eq_zero,or_iff_right (inv_ne_zero (gram_ne hv))]

theorem orthogonal (hv : v ≠ 0) (hu : u ≠ 0) :
    (proj v).comp (proj u) = 0 ↔ inner ℂ (carrierFeature v) (carrierFeature u) = 0 := by
  rw [← vanishes hv]
  constructor
  · intro e
    have t : proj v (proj u u) = 0 := congrArg (fun A : Operators => A u) e
    rwa [fixes hu] at t
  · intro e
    apply LinearMap.ext
    intro f
    rw [LinearMap.comp_apply,apply_proj u f,map_smul,e,smul_zero]
    rfl

#print axioms gram_ne
#print axioms apply_proj
#print axioms fixes
#print axioms ne_zero
#print axioms idem
#print axioms scalar_corner
#print axioms primitive
#print axioms self_adjoint
#print axioms atom
#print axioms Atom.fixed
#print axioms Atom.representative
#print axioms distinct
#print axioms vanishes
#print axioms orthogonal
end Drk.FPL.CubicRay
