import PrimeDirectCyclotomic
import PrimeDirectAlgebra

/-!
# Finite mixtures of Fourier phases with odd periods

Two odd periods m and n are both covered by the odd period mn. Thus
the union of the fields ℚ(ζ_{4m}) over all odd m is a field H. Every
finite expression built from these constants stays in H, including
expressions that mix different periods at different steps. No assertion
is made about limits of infinite sequences.
-/

noncomputable section
namespace CompactDualSpectrum.Direct

open CompactDualSpectrum.PrimeChart

/-- The smaller generator remains a root at any multiple of its period. -/
theorem cyclo_mono {m n : ℕ} (hm : Odd m) (hn : Odd n) (h : m ∣ n) :
    cyclo m ≤ cyclo n := by
  let ζ := fun k : ℕ => Complex.exp (2 * ↑Real.pi * Complex.I / ↑(4*k : ℕ))
  change IntermediateField.adjoin ℚ {ζ m} ≤ IntermediateField.adjoin ℚ {ζ n}
  apply IntermediateField.adjoin_simple_le_iff.mpr
  change ζ m ∈ cyclo n
  apply cyclo_mem hn
  have hp : ζ m ^ (4*m) = 1 :=
    (Complex.isPrimitiveRoot_exp _ (Nat.mul_pos (by decide : 0 < 4) hm.pos).ne').pow_eq_one
  obtain ⟨k, rfl⟩ := h
  rw [← Nat.mul_assoc, pow_mul, hp, one_pow]

private theorem common_period {x y : ℂ} {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (hx : x ∈ cyclo m) (hy : y ∈ cyclo n) :
    x ∈ cyclo (m*n) ∧ y ∈ cyclo (m*n) :=
  ⟨cyclo_mono hm (hm.mul hn) (dvd_mul_right m n) hx,
    cyclo_mono hn (hm.mul hn) (dvd_mul_left n m) hy⟩

/-- Directed union of cyclotomic fields with odd Fourier periods and i. -/
def H : Subfield ℂ where
  carrier := {z | ∃ m : ℕ, Odd m ∧ z ∈ cyclo m}
  zero_mem' := ⟨1, odd_one, (cyclo 1).zero_mem⟩
  one_mem' := ⟨1, odd_one, (cyclo 1).one_mem⟩
  neg_mem' := by
    rintro x ⟨m, hm, hx⟩
    exact ⟨m, hm, (cyclo m).neg_mem hx⟩
  inv_mem' := by
    rintro x ⟨m, hm, hx⟩
    exact ⟨m, hm, (cyclo m).inv_mem hx⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    obtain ⟨hu, hv⟩ := common_period hm hn hx hy
    exact ⟨m*n, hm.mul hn, (cyclo _).add_mem hu hv⟩
  mul_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    obtain ⟨hu, hv⟩ := common_period hm hn hx hy
    exact ⟨m*n, hm.mul hn, (cyclo _).mul_mem hu hv⟩

theorem mem_H_iff {z : ℂ} : z ∈ H ↔ ∃ m : ℕ, Odd m ∧ z ∈ cyclo m := Iff.rfl

theorem H_no_two : ∀ u ∈ H, u^2 ≠ (2 : ℂ) := by
  rintro u ⟨m, hm, hu⟩
  exact cyclo_no_two m hm u hu

theorem H_root {m : ℕ} (hm : Odd m) {z : ℂ} (hz : z^(4*m) = 1) : z ∈ H :=
  ⟨m, hm, cyclo_mem hm hz⟩

theorem H_odd_root {m : ℕ} (hm : Odd m) {z : ℂ} (hz : z^m = 1) : z ∈ H :=
  ⟨m, hm, cyclo_root_mem hm hz⟩

theorem K_le_H : K ≤ H := by
  intro z hz
  obtain ⟨a, b, rfl⟩ := mem_K_iff.mp hz
  exact ⟨1, odd_one, cyclo_gauss_mem odd_one a b⟩

theorem H_star {z : ℂ} (hz : z ∈ H) : star z ∈ H := by
  obtain ⟨m, hm, hu⟩ := hz
  exact ⟨m, hm, cyclo_star_mem hm hu⟩

theorem H_kernel {a b c d : ℂ} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (hd : d ∈ H) :
    normalizedCompactKernel (a, b) (c, d) ∈ H :=
  H.inv_mem (H.pow_mem (H.add_mem H.one_mem
    (H.add_mem (H.mul_mem ha (H_star hc)) (H.mul_mem hb (H_star hd)))) 3)

theorem H_quadratic {z : ℂ} (hz : z ∈ H) : Plane.quadraticResponse z ∈ H :=
  H_kernel hz (H.pow_mem hz 2) H.one_mem H.one_mem

/-- The original expression language also preserves the enlarged field. -/
theorem Expr.eval_mem_H (e : Expr) {x y : ℂ} (hx : x ∈ H) (hy : y ∈ H) :
    e.eval x y ∈ H := by
  induction e with
  | rat q => simp [Expr.eval]
  | imag => exact ⟨1, odd_one, cyclo_I_mem odd_one⟩
  | left => exact hx
  | right => exact hy
  | neg _ ha => exact H.neg_mem ha
  | add _ _ ha hb => exact H.add_mem ha hb
  | sub _ _ ha hb => exact H.sub_mem ha hb
  | mul _ _ ha hb => exact H.mul_mem ha hb
  | inv _ ha => exact H.inv_mem ha
  | div _ _ ha hb => exact H.div_mem ha hb
  | conj _ ha => exact H_star ha
  | pow _ n ha => exact H.pow_mem ha n
  | kernel _ _ _ _ ha hb hc hd => exact H_kernel ha hb hc hd

theorem Expr.evolve_mem_H (steps : ℕ → Expr × Expr) {x y : ℂ} (hx : x ∈ H) (hy : y ∈ H)
    (n : ℕ) : (Expr.evolve steps x y n).1 ∈ H ∧ (Expr.evolve steps x y n).2 ∈ H := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ n ih =>
    exact ⟨(steps n).1.eval_mem_H ih.1 ih.2, (steps n).2.eval_mem_H ih.1 ih.2⟩

/-- Each phase leaf can have its own period. Composition applies any
original expression to two new inputs. The kernel constructor accepts
four independent expressions as the two chart points. -/
inductive FourierExpr where
  | left
  | right
  | phase (m : ℕ) (hm : Odd m) (z : ℂ) (hz : z^(4*m) = 1)
  | comp (e : Expr) (a b : FourierExpr)
  | kernel (a b c d : FourierExpr)

namespace FourierExpr

def eval (e : FourierExpr) (x y : ℂ) : ℂ :=
  match e with
  | .left => x
  | .right => y
  | .phase _ _ z _ => z
  | .comp f a b => f.eval (a.eval x y) (b.eval x y)
  | .kernel a b c d =>
      normalizedCompactKernel (a.eval x y, b.eval x y) (c.eval x y, d.eval x y)

theorem eval_mem (e : FourierExpr) {x y : ℂ} (hx : x ∈ H) (hy : y ∈ H) :
    e.eval x y ∈ H := by
  induction e with
  | left => exact hx
  | right => exact hy
  | phase _ hm _ hz => exact H_root hm hz
  | comp f _ _ ha hb => exact f.eval_mem_H ha hb
  | kernel _ _ _ _ ha hb hc hd => exact H_kernel ha hb hc hd

theorem eval_no_two (e : FourierExpr) {x y : ℂ} (hx : x ∈ H) (hy : y ∈ H) :
    (e.eval x y)^2 ≠ (2 : ℂ) := H_no_two _ (e.eval_mem hx hy)

/-- A finite number of stages may introduce new phases at every stage. -/
def evolve (steps : ℕ → FourierExpr × FourierExpr) (x y : ℂ) : ℕ → ℂ × ℂ
  | 0 => (x, y)
  | n+1 =>
    let p := evolve steps x y n
    ((steps n).1.eval p.1 p.2, (steps n).2.eval p.1 p.2)

theorem evolve_mem (steps : ℕ → FourierExpr × FourierExpr) {x y : ℂ}
    (hx : x ∈ H) (hy : y ∈ H) (n : ℕ) :
    (evolve steps x y n).1 ∈ H ∧ (evolve steps x y n).2 ∈ H := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ n ih =>
    exact ⟨(steps n).1.eval_mem ih.1 ih.2, (steps n).2.eval_mem ih.1 ih.2⟩

end FourierExpr

#print axioms cyclo_mono
#print axioms H_no_two
#print axioms H_root
#print axioms K_le_H
#print axioms H_star
#print axioms H_kernel
#print axioms H_quadratic
#print axioms Expr.eval_mem_H
#print axioms Expr.evolve_mem_H
#print axioms FourierExpr.eval_no_two
#print axioms FourierExpr.evolve_mem

end CompactDualSpectrum.Direct
