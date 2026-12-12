import NativeHyperbolicFiniteLimits
import NativeHyperbolicConvergence

/-! Positive semidefiniteness of the exact native hyperbolic kernel on the
constructed Gaussian-rational ball. Finite positive truncations and their proved
rational error estimates suffice; no Hilbert completion or PSD premise is used. -/
set_option genInjectivity false
namespace Concise.NativeHyperbolicKernelPositive
open NativeGaussianRational (Scalar ofRat norm)
open NativeGaussianScalarAlgebra (star)
open NativeDatumPointGeometry (Point scalarOps)
open NativeDatumKernelDomain (Ball overlap)
open NativeHyperbolicSeries (partialSum)
open NativeHyperbolicFiniteGram (Row rowResponse gram)
open NativeHyperbolicFiniteLimits (Converges converges_constant converges_add converges_scale)

def kernel (z w : Point) : Scalar :=
  NativeJointGenericSentence.kernel (Index := Unit) scalarOps false z w

def rowsSection (rows : List Row) (z : Point) : Scalar :=
  NativeJointGenericSentence.rowsSection (Index := Unit) scalarOps false rows z

def exactGram (rows more : List Row) : Scalar :=
  rows.foldr (fun r acc => star r.1 * rowsSection more r.2 + acc) 0

theorem kernel_converges (z w : Point) (hz : Ball z) (hw : Ball w) :
    Converges (fun n => partialSum n (overlap z w)) (kernel z w) := by
  intro epsilon he
  obtain ⟨N,hN⟩ := NativeHyperbolicConvergence.native_ball_error_small z w hz hw epsilon he
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hx : partialSum n (overlap z w) - kernel z w =
      -(kernel z w - partialSum n (overlap z w)) := by grind
  rw [hx, NativeHyperbolicRemainderBounds.norm_neg]
  exact h

theorem rowResponse_converges (rows : List Row) (z : Point) (hz : Ball z)
    (hrows : ∀ r ∈ rows, Ball r.2) :
    Converges (fun n => rowResponse n rows z) (rowsSection rows z) := by
  induction rows with
  | nil => exact converges_constant 0
  | cons r rows ih =>
    have hr : Ball r.2 := hrows r (by simp)
    have ht : ∀ a ∈ rows, Ball a.2 := fun a ha => hrows a (by simp [ha])
    change Converges (fun n => r.1 * partialSum n (overlap z r.2) + rowResponse n rows z)
      (r.1 * kernel z r.2 + rowsSection rows z)
    exact converges_add (converges_scale (kernel_converges z r.2 hz hr) r.1) (ih ht)

theorem gram_converges (rows more : List Row)
    (hrows : ∀ r ∈ rows, Ball r.2) (hmore : ∀ r ∈ more, Ball r.2) :
    Converges (fun n => gram n rows more) (exactGram rows more) := by
  induction rows with
  | nil => exact converges_constant 0
  | cons r rows ih =>
    have hr : Ball r.2 := hrows r (by simp)
    have ht : ∀ a ∈ rows, Ball a.2 := fun a ha => hrows a (by simp [ha])
    change Converges (fun n => star r.1 * rowResponse n more r.2 + gram n rows more)
      (star r.1 * rowsSection more r.2 + exactGram rows more)
    exact converges_add (converges_scale (rowResponse_converges more r.2 hr hmore) (star r.1))
      (ih ht)

/-- The unchanged reciprocal-cubic native kernel has a nonnegative real Gram
form for every finite list of ball points and arbitrary Gaussian coefficients. -/
theorem exact_kernel_positive (rows : List Row) (hrows : ∀ r ∈ rows, Ball r.2) :
    ∃ e : Rat, 0 ≤ e ∧ exactGram rows rows = ofRat e :=
  NativeHyperbolicFiniteLimits.nonnegative_real_limit (gram_converges rows rows hrows hrows)
    (fun n => NativeHyperbolicFiniteGram.gram_positive n rows)

theorem exact_gram_real (rows : List Row) (hrows : ∀ r ∈ rows, Ball r.2) :
    (exactGram rows rows).im = 0 := by
  obtain ⟨e,_,h⟩ := exact_kernel_positive rows hrows
  rw [h]
  rfl

theorem exact_gram_nonnegative (rows : List Row) (hrows : ∀ r ∈ rows, Ball r.2) :
    0 ≤ (exactGram rows rows).re := by
  obtain ⟨e,he,h⟩ := exact_kernel_positive rows hrows
  rw [h]
  exact he

end Concise.NativeHyperbolicKernelPositive
