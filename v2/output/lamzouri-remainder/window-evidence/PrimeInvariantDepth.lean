import PrimeInvariantCM
import PrimeInvariantComponents
import PrimePoleHeight

/-!
# Lower bounds for a nonconstant rational function constant on the orbits

The graph is parametrized by the rational group A in the geometric group E.
The hypotheses distinguish the coincidence geometry and the CM description
of subgroup components from the counting and arithmetic proved here.
-/

namespace CompactDualSpectrum.GridComparison.P256

variable {A E ι : Type*} [AddCommGroup A] [AddCommGroup E] [Fintype ι]

def rotationGraph (e : A →+ E) (r : ℤ) : A →+ E × E where
  toFun x := (e x, e (r • x))
  map_zero' := by simp
  map_add' x y := by simp [smul_add]

/-- A component through zero whose sum stays in D is an elliptic subgroup
by irreducibility. The map α is the second projection composed with the
dual of the first. This interface states the external geometric facts. -/
def SubgroupCM {e : A →+ E} {r : ℤ} {h : ℕ}
    (L : CoincidenceData (rotationGraph e r) ι h) : Prop :=
  ∀ i, (0 : E × E) ∈ L.C i →
    (∀ z ∈ L.C i, ∀ w ∈ L.C i, z+w ∈ L.D) →
    ∃ (α : E →+ E) (u v : ℤ), frobeniusNorm u v = (L.m i : ℤ)^2 ∧
      (∀ t : A, α (e t) = e ((u+v) • t)) ∧
      (∀ z ∈ L.C i, α z.1 = L.m i • z.2)

variable [Fintype A]

theorem orbit_label_degree (hn : nR.Prime) (hc : Fintype.card A = nR)
    (G : A) (ho : addOrderOf G = nR)
    {e : A →+ E} (hinj : Function.Injective e)
    {r : ℤ} (hr : (r : ZMod nR)^2 + (r : ZMod nR) + 1 = 0)
    {h : ℕ} (L : CoincidenceData (rotationGraph e r) ι h) (hcm : SubgroupCM L) :
    nR ≤ 2*h^2 := by
  by_contra! hs
  obtain ⟨i,hfull,hadd⟩ := L.forced_component (by rwa [hc]) (by rwa [hc])
  obtain ⟨α,u,v,hN,hact,hcomp⟩ := hcm i (by simpa using hfull 0) hadd
  have he := hcomp _ (hfull G)
  change α (e G) = L.m i • e (r • G) at he
  rw [hact, ← map_nsmul] at he
  have he' : (u+v) • G = (r * (L.m i : ℤ)) • G := by
    rw [mul_comm, mul_smul, natCast_zsmul]
    exact hinj he
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr
    (show ((u+v) - r * (L.m i : ℤ)) • G = 0 by rw [sub_smul, he', sub_self])
  rw [ho, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero,
      Int.cast_mul, Int.cast_natCast] at hd
  have hl := invariant_cm_floor hn r u v (L.m i) (L.pos i) hr hd hN
  exact hs.not_ge (hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (L.component_degree_le i) _)))

theorem orbit_label_depth {K I : Type*} [Field K] (H : PoleHeight K I)
    {f : K} {d : ℕ} (hf : H.AtDepth f d)
    (hn : nR.Prime) (hc : Fintype.card A = nR)
    (G : A) (ho : addOrderOf G = nR)
    {e : A →+ E} (hinj : Function.Injective e)
    {r : ℤ} (hr : (r : ZMod nR)^2 + (r : ZMod nR) + 1 = 0)
    (L : CoincidenceData (rotationGraph e r) ι (H.height f)) (hcm : SubgroupCM L) :
    126 ≤ d := by
  have hl := orbit_label_degree hn hc G ho hinj hr L hcm
  by_contra! hs
  have hu : H.height f ≤ 3 * 2^125 :=
    (H.formula_height hf).trans (Nat.mul_le_mul_left _
      (pow_le_pow_right₀ (by decide) (by omega)))
  have hn' : 2 * (3 * 2^125)^2 < nR := by decide +kernel
  exact hn'.not_ge (hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)))

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.orbit_label_degree
#print axioms CompactDualSpectrum.GridComparison.P256.orbit_label_depth
