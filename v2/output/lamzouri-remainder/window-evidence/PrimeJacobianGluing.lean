import PrimeJacobianCompression

/-!
# Gluing along the 3-torsion of the elliptic factors

This is an abstract calculation on points. In addition to the projection
relations, we assume that the companion embeds as the common kernel of
the two pushforwards. A statement about all fixed points of the rotation
appears only in the last injectivity criterion.
-/

namespace CompactDualSpectrum.JacobianPairing

/-- The subgroup killed by 3, including zero. -/
def threePart (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | (3 : ℕ) • x = 0}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := by
    change (3 : ℕ) • x = 0 at hx
    change (3 : ℕ) • y = 0 at hy
    exact (smul_add (3 : ℕ) x y).trans (by rw [hx, hy, add_zero])
  neg_mem' {x} hx := by
    change (3 : ℕ) • x = 0 at hx
    exact (smul_neg (3 : ℕ) x).trans (by rw [hx, neg_zero])

variable {J E : Type*} [AddCommGroup J] [AddCommGroup E]

structure Companion (H : JacobianPairing J E) (B : Type*) [AddCommGroup B] where
  j : B →+ J
  inj : Function.Injective j
  range_iff (z : J) : z ∈ j.range ↔ H.q₀ z = 0 ∧ H.q₁ z = 0

namespace Companion

variable {B : Type*} [AddCommGroup B] {H : JacobianPairing J E} (C : H.Companion B)

def sumMap : E × E × B →+ J where
  toFun z := H.i₀ z.1 + H.i₁ z.2.1 + C.j z.2.2
  map_zero' := by simp
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel

theorem difference_in_range (x : E) :
    H.i₁ x - H.i₀ x ∈ C.j.range ↔ (3 : ℕ) • x = 0 := by
  rw [C.range_iff, map_sub, map_sub, H.g₀₁, H.g₀₀, H.g₁₁, H.g₁₀,
    show -x - (2 : ℤ) • x = -((3 : ℕ) • x) by module,
    show (2 : ℤ) • x - -x = (3 : ℕ) • x by module, neg_eq_zero, and_self]

/-- The partner of each point killed by 3 is unique and is itself killed by 3. -/
theorem unique_partner {x : E} (hx : (3 : ℕ) • x = 0) :
    ∃! b : B, C.j b = H.i₁ x - H.i₀ x ∧ (3 : ℕ) • b = 0 := by
  obtain ⟨b, hb⟩ := (C.difference_in_range x).mpr hx
  refine ⟨b, ⟨hb, C.inj ?_⟩, fun _ h => C.inj (h.1.trans hb.symm)⟩
  rw [map_nsmul, hb, smul_sub, ← map_nsmul, ← map_nsmul, hx, map_zero, map_zero,
    sub_self, map_zero]

/-- The kernel is exactly the graph of the partner on the anti-diagonal. -/
theorem kernel_iff (x y : E) (b : B) :
    (x,y,b) ∈ C.sumMap.ker ↔
      (3 : ℕ) • x = 0 ∧ y = -x ∧ C.j b = H.i₁ x - H.i₀ x := by
  change H.i₀ x + H.i₁ y + C.j b = 0 ↔ _
  constructor
  · intro h
    obtain ⟨h₀, h₁⟩ := (C.range_iff (C.j b)).mp ⟨b, rfl⟩
    have hy : y = -x := by
      have hp := congrArg H.q₀ h
      have hq := congrArg H.q₁ h
      rw [map_add, map_add, H.g₀₀, H.g₀₁, h₀, add_zero, map_zero] at hp
      rw [map_add, map_add, H.g₁₀, H.g₁₁, h₁, add_zero, map_zero] at hq
      apply eq_neg_of_add_eq_zero_left
      calc
        y + x = ((2 : ℤ) • x + -y) + (-x + (2 : ℤ) • y) := by module
        _ = 0 := by rw [hp, hq, add_zero]
    have hb : C.j b = H.i₁ x - H.i₀ x := by
      rw [hy, map_neg] at h
      rw [eq_neg_of_add_eq_zero_right h]
      abel
    exact ⟨(C.difference_in_range x).mp ⟨b, hb⟩, hy, hb⟩
  · rintro ⟨_, rfl, hb⟩
    rw [hb, map_neg]
    abel

/-- The graph relation defines an additive map on 3-torsion. -/
noncomputable def glue : threePart E →+ threePart B where
  toFun x := ⟨(C.unique_partner x.property).choose, (C.unique_partner x.property).choose_spec.1.2⟩
  map_zero' := by
    apply Subtype.ext
    apply C.inj
    exact (C.unique_partner (x := 0) (smul_zero _)).choose_spec.1.1.trans (by simp)
  map_add' x y := by
    apply Subtype.ext
    apply C.inj
    change C.j (C.unique_partner (x+y).property).choose =
      C.j ((C.unique_partner x.property).choose + (C.unique_partner y.property).choose)
    rw [map_add, (C.unique_partner (x+y).property).choose_spec.1.1,
      (C.unique_partner x.property).choose_spec.1.1,
      (C.unique_partner y.property).choose_spec.1.1, AddSubgroup.coe_add, map_add, map_add]
    abel

theorem glue_spec (x : threePart E) : C.j (C.glue x) = H.i₁ x - H.i₀ x :=
  (C.unique_partner x.property).choose_spec.1.1

/-- Projection to the first coordinate identifies the whole kernel with
the 3-torsion of E, independently of whether the partner map is injective. -/
noncomputable def kernelEquiv : C.sumMap.ker ≃+ threePart E where
  toFun z := ⟨z.val.1, ((C.kernel_iff _ _ _).mp z.property).1⟩
  invFun x := ⟨(x.val, -x.val, (C.glue x).val),
    (C.kernel_iff _ _ _).mpr ⟨x.property, rfl, C.glue_spec x⟩⟩
  left_inv := by
    rintro ⟨⟨x, y, b⟩, h⟩
    obtain ⟨hx, hy, hb⟩ := (C.kernel_iff x y b).mp h
    exact Subtype.ext (Prod.ext rfl (Prod.ext hy.symm
      (C.inj ((C.glue_spec ⟨x, hx⟩).trans hb.symm))))
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Extra geometric inputs for injectivity. Fixed points of the rotation
must lie in the companion, and the rotation must carry i₁ to i₀. -/
theorem glue_injective (hr : ∀ x : E, H.R (H.i₁ x) = H.i₀ x)
    (hfix : ∀ z : J, H.R z = z → z ∈ C.j.range) : Function.Injective C.glue := by
  apply (injective_iff_map_eq_zero C.glue).mpr
  intro x hx
  have he := C.glue_spec x
  rw [hx, AddSubgroup.coe_zero, map_zero, eq_comm, sub_eq_zero] at he
  have hf : H.R (H.i₀ x) = H.i₀ x := (congrArg H.R he.symm).trans (hr x)
  have h₁ := ((C.range_iff _).mp (hfix _ hf)).2
  rw [H.g₁₀, neg_eq_zero] at h₁
  exact Subtype.ext h₁

end Companion
end CompactDualSpectrum.JacobianPairing

#print axioms CompactDualSpectrum.JacobianPairing.Companion.unique_partner
#print axioms CompactDualSpectrum.JacobianPairing.Companion.kernel_iff
#print axioms CompactDualSpectrum.JacobianPairing.Companion.glue_spec
#print axioms CompactDualSpectrum.JacobianPairing.Companion.kernelEquiv
#print axioms CompactDualSpectrum.JacobianPairing.Companion.glue_injective
