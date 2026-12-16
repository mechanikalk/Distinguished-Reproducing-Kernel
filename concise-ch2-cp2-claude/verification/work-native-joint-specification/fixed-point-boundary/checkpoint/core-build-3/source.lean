import NativeJointOperatorScalarsCore
set_option genInjectivity false

/-! A sufficient geometric boundary for excluding characteristic two in the
generated operator ring. Fixed-point-freeness is an explicit premise, not a
consequence of the previously extracted point-group/quarter-turn hypotheses.
This module derives no scalar field and changes no native inference rule. -/
namespace Concise.NativeJointFixedPointFreeCore
open NativeJointOperatorScalarsCore
universe u v
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G)

/-- The zero point is the only fixed point. -/
def FixedPointFree : Prop := ∀ x, J.act x = x → x = G.zero

theorem neg_eq_self_of_double_zero {x : Point} (h : G.add x x = G.zero) : G.neg x = x :=
  G.add_right_cancel ((G.neg_add x).trans h.symm)

/-- A two-torsion point would produce a fixed point Jx+x, then be fixed itself. -/
theorem no_two_torsion (hfree : FixedPointFree G J) {x : Point}
    (h : G.add x x = G.zero) : x = G.zero := by
  have hn : G.neg x = x := neg_eq_self_of_double_zero G h
  have hy : J.act (G.add (J.act x) x) = G.add (J.act x) x := by
    rw [J.additive, J.square, hn, G.add_comm x (J.act x)]
  have hy0 : G.add (J.act x) x = G.zero := hfree _ hy
  have hj : J.act x = G.neg x := G.add_right_cancel (hy0.trans (G.neg_add x).symm)
  exact hfree x (hj.trans hn)

/-- This hypothesis is exactly the absence of two-torsion for a quarter-turn. -/
theorem fixedPointFree_iff_no_two_torsion :
    FixedPointFree G J ↔ ∀ x, G.add x x = G.zero → x = G.zero := by
  constructor
  · intro h x hx
    exact no_two_torsion G J h hx
  · intro h x hx
    have hn : G.neg x = x := (J.square x).symm.trans ((congrArg J.act hx).trans hx)
    apply h x
    exact (congrArg (fun y => G.add y x) hn.symm).trans (G.neg_add x)

def twoWord : ScalarWord := .add .one .one

theorem generated_two_ne_zero (hfree : FixedPointFree G J)
    (w : Point) (hw : w ≠ G.zero) :
    ¬ ScalarWord.Equivalent G J twoWord .zero := by
  intro h
  exact hw (no_two_torsion G J hfree (h w))

/-- Only the orthogonality and anisotropy propositions are needed here; no
field laws, order, complex numbers or readout are present in this implication. -/
theorem fixedPointFree_of_orthogonal_anisotropic {Value : Type v}
    (pairing : Point → Point → Value) (z : Value)
    (orthogonal : ∀ x, pairing x (J.act x) = z)
    (anisotropic : ∀ x, pairing x x = z → x = G.zero) : FixedPointFree G J := by
  intro x hx
  have h := orthogonal x
  rw [hx] at h
  exact anisotropic x h

theorem generated_two_ne_zero_of_pairing {Value : Type v}
    (pairing : Point → Point → Value) (z : Value)
    (orthogonal : ∀ x, pairing x (J.act x) = z)
    (anisotropic : ∀ x, pairing x x = z → x = G.zero)
    (w : Point) (hw : w ≠ G.zero) :
    ¬ ScalarWord.Equivalent G J twoWord .zero :=
  generated_two_ne_zero G J
    (fixedPointFree_of_orthogonal_anisotropic G J pairing z orthogonal anisotropic) w hw

end Concise.NativeJointFixedPointFreeCore
