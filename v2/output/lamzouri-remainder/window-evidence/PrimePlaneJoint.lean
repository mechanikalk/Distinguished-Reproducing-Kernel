import PrimePlaneDimension
import PrimePlaneOrbit
import PrimePlaneConic

/-!
# The simultaneous projective dimension of P-256 translation and doubling

The lower bound quantifies over every assignment of projective points.
It does not require a character formula, the preservation of a plane curve
or compatibility with a Hermitian metric.
-/

namespace CompactDualSpectrum.Plane

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint base_order_multiple base_order order_prime)
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

variable {d : ℕ}

/-- A model on homogeneous representatives. Both output scales may depend on
the point. The maps may even have a kernel disjoint from the encoded set. -/
def JointModel (d : ℕ) : Prop :=
  ∃ (v : P256.E.Point → Space d) (T B : Module.End ℂ (Space d)),
    (∀ P, v P ≠ 0) ∧
    (∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q) ∧
    (∀ P, ∃ t : ℂ, t ≠ 0 ∧ T (v P) = t • v (P+basePoint)) ∧
    (∀ P, ∃ t : ℂ, t ≠ 0 ∧ B (v P) = t • v ((2 : ℕ) • P))

private theorem orbit_dimension {n : ℕ} (hp : n.Prime)
    (w : ℕ → Space d) (hw : w n = w 0)
    (T B : Module.End ℂ (Space d)) (sep : ∀ a : ℂ, a ≠ 0 → w 1 ≠ a • w 0)
    (hT : ∀ i : ℕ, ∃ t : ℂ, t ≠ 0 ∧ T (w i) = t • w (i+1))
    (hB : ∀ i : ℕ, ∃ t : ℂ, t ≠ 0 ∧ B (w i) = t • w (2*i)) :
    orderOf (2 : ZMod n) ≤ d := by
  obtain ⟨A,b,hA,⟨c,hc,hc'⟩,hb0,hb'⟩ :=
    normalize_orbit hp.pos w hw T B hT hB
  have hne (a : ℂ) (ha : a ≠ 0) : A (w 0) ≠ a • w 0 := by
    intro he
    apply sep (c⁻¹*a) (mul_ne_zero (inv_ne_zero hc) ha)
    rw [mul_smul, ← he, hc', inv_smul_smul₀ hc]
  exact normalized_dimension hp A B (w 0) hA hne b (hb0 0) hb'

theorem JointModel.lower (model : JointModel d) : (nR - 1)/2 ≤ d := by
  obtain ⟨v,T,B,_,sep,ht,hb⟩ := model
  let w : ℕ → Space d := fun i => v (i • basePoint)
  have hw : w nR = w 0 := by simp only [w, base_order_multiple, zero_nsmul]
  have hT (i : ℕ) : ∃ t : ℂ, t ≠ 0 ∧ T (w i) = t • w (i+1) := by
    simpa only [w, succ_nsmul] using ht (i • basePoint)
  have hB (i : ℕ) : ∃ t : ℂ, t ≠ 0 ∧ B (w i) = t • w (2*i) := by
    simpa only [w, mul_smul] using hb (i • basePoint)
  rw [← double_period]
  refine orbit_dimension order_prime w hw T B ?_ hT hB
  intro a ha h
  have heq := sep _ _ a ha h
  rw [one_smul, zero_nsmul] at heq
  have ho := base_order
  rw [heq, addOrderOf_zero] at ho
  exact order_prime.ne_one ho.symm

private theorem lift_map {X Y : Projectivization ℂ (Space d)}
    (T : Module.End ℂ (Space d)) (ht : Function.Injective T)
    (he : Projectivization.map T ht X = Y) :
    ∃ t : ℂ, t ≠ 0 ∧ T X.rep = t • Y.rep := by
  have nz : T X.rep ≠ 0 := fun h =>
    X.rep_nonzero (ht (h.trans (map_zero T).symm))
  have eq : Projectivization.mk ℂ (T X.rep) nz =
      Projectivization.mk ℂ Y.rep Y.rep_nonzero := by
    rw [← Projectivization.map_mk T ht X.rep X.rep_nonzero,
      Projectivization.mk_rep, Projectivization.mk_rep, he]
  obtain ⟨t,ht'⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp eq
  exact ⟨t, fun h => nz (by rw [← ht', h, zero_smul]), ht'.symm⟩

theorem joint_dimension (f : P256.E.Point → Projectivization ℂ (Space d))
    (hf : Function.Injective f) (T B : Module.End ℂ (Space d))
    (ht : Function.Injective T) (hb : Function.Injective B)
    (shift : ∀ P, Projectivization.map T ht (f P) = f (P+basePoint))
    (double : ∀ P, Projectivization.map B hb (f P) = f ((2 : ℕ) • P)) :
    (nR - 1)/2 ≤ d := by
  apply JointModel.lower
  refine ⟨fun P => (f P).rep,T,B,fun P => (f P).rep_nonzero,?_,
    fun P => lift_map T ht (shift P),fun P => lift_map B hb (double P)⟩
  intro P Q a _ he
  apply hf
  rw [← (f P).mk_rep, ← (f Q).mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨a,he.symm⟩

theorem no_joint_CP2 (f : P256.E.Point → CP2) (hf : Function.Injective f)
    (T B : Module.End ℂ (Space 3)) (ht : Function.Injective T) (hb : Function.Injective B)
    (shift : ∀ P, Projectivization.map T ht (f P) = f (P+basePoint)) :
    ¬ ∀ P, Projectivization.map B hb (f P) = f ((2 : ℕ) • P) := by
  intro double
  exact (by decide +kernel : ¬ (nR - 1)/2 ≤ 3)
    (joint_dimension f hf T B ht hb shift double)

#print axioms JointModel.lower
#print axioms joint_dimension
#print axioms no_joint_CP2

end CompactDualSpectrum.Plane
