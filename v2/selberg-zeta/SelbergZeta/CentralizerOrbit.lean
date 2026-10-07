import SelbergZeta.SubgroupDomain
import SelbergZeta.GeometricTrace
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
Conjugacy classes are parametrized by actual right cosets of the centralizer.
The orbital class sum unfolds over the subgroup domain constructed from those
cosets. No centralizer fundamental domain or orbit bijection is assumed.
-/

noncomputable section

open MeasureTheory
open scoped Pointwise

namespace SelbergZeta

variable {G : Type*} [Group G]

theorem centralizer_rightRel_iff (a r t : G) :
    QuotientGroup.rightRel (Subgroup.centralizer {a}) r t ↔
      r⁻¹ * a * r = t⁻¹ * a * t := by
  rw [QuotientGroup.rightRel_apply, Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    have hc := congrArg (fun z ↦ t⁻¹ * z * r) h
    simpa [mul_assoc] using hc.symm
  · intro h
    have hc := congrArg (fun z ↦ t * z * r⁻¹) h
    simpa [mul_assoc] using hc.symm

def centralizerClassMap (a : G) :
    Quotient (QuotientGroup.rightRel (Subgroup.centralizer {a})) →
      {g : G // ConjClasses.mk g = ConjClasses.mk a} :=
  Quotient.lift (fun r ↦ ⟨r⁻¹ * a * r, ConjClasses.mk_eq_mk_iff_isConj.mpr
    (isConj_iff.mpr ⟨r, by simp [mul_assoc]⟩)⟩)
    (fun r t h ↦ Subtype.ext ((centralizer_rightRel_iff a r t).mp h))

theorem centralizerClassMap_bijective (a : G) : Function.Bijective (centralizerClassMap a) := by
  constructor
  · intro q r
    induction q using Quotient.inductionOn with | h x =>
      induction r using Quotient.inductionOn with | h y =>
        intro he
        exact Quotient.sound ((centralizer_rightRel_iff a x y).mpr (congrArg Subtype.val he))
  · rintro ⟨g, hg⟩
    obtain ⟨r, hr⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hg.symm)
    refine ⟨Quotient.mk _ r⁻¹, Subtype.ext ?_⟩
    simpa only [centralizerClassMap, Quotient.lift_mk, inv_inv] using hr

def centralizerConjugacyEquiv (a : G) :
    Quotient (QuotientGroup.rightRel (Subgroup.centralizer {a})) ≃
      {g : G // ConjClasses.mk g = ConjClasses.mk a} :=
  Equiv.ofBijective (centralizerClassMap a) (centralizerClassMap_bijective a)

theorem centralizerConjugacyEquiv_apply (a : G)
    (q : Quotient (QuotientGroup.rightRel (Subgroup.centralizer {a}))) :
    (centralizerConjugacyEquiv a q : G) = q.out⁻¹ * a * q.out :=
  (congrArg (fun r ↦ (centralizerConjugacyEquiv a r : G)) (Quotient.out_eq q)).symm

variable {X : Type*} [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]
    [Countable G] (μ : Measure X) [SMulInvariantMeasure G X μ] {D : Set X}

/-- The centralizer-domain orbital integral, obtained by a proved coset unfolding. -/
theorem conjugacyOrbitalSum_eq_centralizer_integral (hD : IsFundamentalDomain G D μ)
    (k : X → X → ℂ) (hk : IsPointPairInvariant (G := G) k) (a : G)
    (hf : IntegrableOn (fun x ↦ k x (a • x))
      (subgroupDomain (Subgroup.centralizer {a}) D) μ) :
    conjugacyOrbitalSum μ D k (ConjClasses.mk a) =
      ∫ x in subgroupDomain (Subgroup.centralizer {a}) D, k x (a • x) ∂μ := by
  rw [integral_subgroupDomain μ (Subgroup.centralizer {a}) hD _ hf]
  change (∑' g : {g : G // ConjClasses.mk g = ConjClasses.mk a},
    ∫ x in D, k x (g.1 • x) ∂μ) = _
  rw [← (centralizerConjugacyEquiv a).tsum_eq
    (fun g ↦ ∫ x in D, k x (g.1 • x) ∂μ)]
  apply tsum_congr
  intro q
  apply integral_congr_ae
  filter_upwards [] with x
  rw [centralizerConjugacyEquiv_apply]
  simpa only [mul_smul, smul_inv_smul] using
    (hk q.out x ((q.out⁻¹ * a * q.out) • x)).symm

end SelbergZeta
