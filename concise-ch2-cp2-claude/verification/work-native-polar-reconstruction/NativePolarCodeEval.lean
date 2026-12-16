import NativePolarCodeCoverage
import NativePolarCodeGraphs

/-! An integer certificate evaluates a term exactly when that same term
has the corresponding Gaussian value. No normalization of codes is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram.GaussianCode
open NativeGaussianRational (Scalar)

private theorem sound {t : GaussianTerm} {c : GaussianCode} (h : Eval t c) : t.Value c.value := by
  induction t generalizing c with
  | zero => rw [(zero_iff _).mp h]; exact .zero
  | one => rw [(one_iff _).mp h]; exact .one
  | imag => rw [(imag_iff _).mp h]; exact .imag
  | neg _ ih =>
    obtain ⟨x,hx,hc⟩ := h
    rw [(neg_iff _ _).mp hc]
    exact .neg (ih hx)
  | add _ _ ih jh =>
    obtain ⟨x,y,hx,hy,hc⟩ := h
    rw [(add_iff _ _ _).mp hc]
    exact .add (ih hx) (jh hy)
  | mul _ _ ih jh =>
    obtain ⟨x,y,hx,hy,hc⟩ := h
    rw [(mul_iff _ _ _).mp hc]
    exact .mul (ih hx) (jh hy)
  | inv _ ih =>
    obtain ⟨x,hx,hc⟩ := h
    obtain ⟨hn,he⟩ := (inv_iff _ _).mp hc
    rw [he]
    exact .inv (ih hx) hn

private theorem complete {t : GaussianTerm} {a : Scalar} (h : t.Value a)
    (c : GaussianCode) (hc : c.value=a) : Eval t c := by
  induction h generalizing c with
  | zero => exact (zero_iff _).mpr hc
  | one => exact (one_iff _).mpr hc
  | imag => exact (imag_iff _).mpr hc
  | @neg _ a _ ih =>
    obtain ⟨x,hx⟩ := onto a
    exact ⟨x,ih x hx,(neg_iff _ _).mpr (by rw [hx,hc])⟩
  | @add _ _ a b _ _ ih jh =>
    obtain ⟨x,hx⟩ := onto a
    obtain ⟨y,hy⟩ := onto b
    exact ⟨x,y,ih x hx,jh y hy,(add_iff _ _ _).mpr (by rw [hx,hy,hc])⟩
  | @mul _ _ a b _ _ ih jh =>
    obtain ⟨x,hx⟩ := onto a
    obtain ⟨y,hy⟩ := onto b
    exact ⟨x,y,ih x hx,jh y hy,(mul_iff _ _ _).mpr (by rw [hx,hy,hc])⟩
  | @inv _ a _ hn ih =>
    obtain ⟨x,hx⟩ := onto a
    exact ⟨x,ih x hx,(inv_iff _ _).mpr (by rw [hx]; exact ⟨hn,hc⟩)⟩

theorem eval_iff (t : GaussianTerm) (c : GaussianCode) :
    Eval t c ↔ GaussianTerm.Value t c.value :=
  ⟨sound,fun h => complete h c rfl⟩

theorem eval_same (t : GaussianTerm) {c d : GaussianCode} (h : c.Same d) :
    Eval t c ↔ Eval t d := by
  rw [eval_iff,eval_iff,(same_iff _ _).mp h]

#print axioms eval_iff
#print axioms eval_same
end Concise.NativeIncidenceDiagram.GaussianCode
