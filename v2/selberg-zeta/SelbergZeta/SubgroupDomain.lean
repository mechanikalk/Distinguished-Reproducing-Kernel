import SelbergZeta.Unfolding
import Mathlib.GroupTheory.Coset.Defs

/-!
Construction of a fundamental domain for a subgroup from a fundamental domain
for the full countable group, using actual right cosets. The construction works
with almost-everywhere disjoint domains and requires no finite-index hypothesis.
-/

noncomputable section

open MeasureTheory Set
open scoped Pointwise

namespace SelbergZeta

variable {G : Type*} [Group G]

theorem rightCoset_mk_subgroup_mul (H : Subgroup G) (h : H) (g : G) :
    Quotient.mk (QuotientGroup.rightRel H) ((h : G) * g) = Quotient.mk _ g :=
  Quotient.sound ⟨h, rfl⟩

theorem exists_subgroup_mul_out (H : Subgroup G) (g : G) :
    ∃ h : H, g = (h : G) * (Quotient.mk (QuotientGroup.rightRel H) g).out := by
  obtain ⟨h, hh⟩ := Quotient.exact
    (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel H) g)).symm
  exact ⟨h, hh.symm⟩

theorem subgroup_coset_pair_injective (H : Subgroup G) :
    Function.Injective (fun p : H × Quotient (QuotientGroup.rightRel H) ↦
      (p.1 : G) * p.2.out) := by
  rintro ⟨h, q⟩ ⟨h', q'⟩ he
  have hq := congrArg (Quotient.mk (QuotientGroup.rightRel H)) he
  simp only [rightCoset_mk_subgroup_mul, Quotient.out_eq] at hq
  subst q'
  have hh : h = h' := Subtype.ext (mul_right_cancel he)
  exact Prod.ext hh rfl

variable {X : Type*} [MulAction G X]

def subgroupDomain (H : Subgroup G) (D : Set X) : Set X :=
  ⋃ q : Quotient (QuotientGroup.rightRel H), q.out • D

variable [MeasurableSpace X] [MeasurableConstSMul G X] [Countable G]
    (μ : Measure X) [SMulInvariantMeasure G X μ] {D : Set X}

omit [MeasurableConstSMul G X] [Countable G] [SMulInvariantMeasure G X μ] in
theorem subgroupDomain_pieces_aedisjoint (H : Subgroup G) (hD : IsFundamentalDomain G D μ) :
    Pairwise (fun q r : Quotient (QuotientGroup.rightRel H) ↦
      AEDisjoint μ (q.out • D) (r.out • D)) := by
  intro q r hqr
  exact hD.aedisjoint (fun h ↦ hqr (Quotient.out_injective h))

/-- No subgroup domain is assumed: it is constructed by the coset union. -/
theorem subgroupDomain_isFundamentalDomain (H : Subgroup G) (hD : IsFundamentalDomain G D μ) :
    IsFundamentalDomain H (subgroupDomain H D) μ := by
  refine ⟨?_, ?_, ?_⟩
  · exact NullMeasurableSet.iUnion
      (fun q : Quotient (QuotientGroup.rightRel H) ↦ hD.nullMeasurableSet_smul q.out)
  · filter_upwards [hD.ae_covers] with x hx
    obtain ⟨g, hg⟩ := hx
    obtain ⟨h, hh⟩ := exists_subgroup_mul_out H g⁻¹
    refine ⟨h⁻¹, Set.mem_iUnion.mpr ⟨Quotient.mk _ g⁻¹, ?_⟩⟩
    rw [mem_smul_set_iff_inv_smul_mem]
    change (Quotient.mk (QuotientGroup.rightRel H) g⁻¹).out⁻¹ • ((h : G)⁻¹ • x) ∈ D
    rw [← mul_smul, ← mul_inv_rev, ← hh, inv_inv]
    exact hg
  · intro h h' hne
    change AEDisjoint μ ((h : G) • subgroupDomain H D) ((h' : G) • subgroupDomain H D)
    simp only [subgroupDomain, smul_set_iUnion, smul_smul, AEDisjoint.iUnion_left_iff,
      AEDisjoint.iUnion_right_iff]
    intro q r
    apply hD.aedisjoint
    intro he
    exact hne (congrArg Prod.fst (subgroup_coset_pair_injective H
      (a₁ := (h, r)) (a₂ := (h', q)) he))

/-- Integration over the constructed subgroup domain splits over its coset pieces. -/
theorem integral_subgroupDomain (H : Subgroup G) (hD : IsFundamentalDomain G D μ)
    (f : X → ℂ) (hf : IntegrableOn f (subgroupDomain H D) μ) :
    (∫ x in subgroupDomain H D, f x ∂μ) =
      ∑' q : Quotient (QuotientGroup.rightRel H), ∫ x in D, f (q.out • x) ∂μ := by
  rw [subgroupDomain, integral_iUnion_ae
    (fun q : Quotient (QuotientGroup.rightRel H) ↦ hD.nullMeasurableSet_smul q.out)
    (subgroupDomain_pieces_aedisjoint μ H hD) hf]
  apply tsum_congr
  intro q
  simpa only [Set.image_smul] using
    (measurePreserving_smul q.out μ).setIntegral_image_emb
      (measurableEmbedding_const_smul q.out) f D

end SelbergZeta
