import NativeHyperbolicKernelPositive

/-! Exact Hermitian and sesquilinear algebra of the native noncompact kernel
and finite row responses. No inner-product structure or model law is supplied. -/
set_option genInjectivity false
namespace Concise.NativeHyperbolicGramAlgebra
open NativeGaussianRational (Scalar ofRat norm)
open NativeGaussianScalarAlgebra (star star_zero star_one star_add star_mul star_neg star_involutive)
open NativeDatumPointGeometry (Point)
open NativeDatumKernelDomain (Ball overlap)
open Lean.Grind.Semiring

abbrev Row := NativeHyperbolicFiniteGram.Row
abbrev kernel := NativeHyperbolicKernelPositive.kernel
abbrev response := NativeHyperbolicKernelPositive.rowsSection
abbrev gram := NativeHyperbolicKernelPositive.exactGram

def BallRows (rows : List Row) : Prop := ∀ r ∈ rows, Ball r.2
def scaleRows (a : Scalar) (rows : List Row) : List Row := rows.map (fun r => (a*r.1,r.2))

theorem ballRows_nil : BallRows [] := by intro r h; cases h
theorem ballRows_cons (r : Row) (rows : List Row) :
    BallRows (r::rows) ↔ Ball r.2 ∧ BallRows rows := by simp [BallRows]
theorem ballRows_append (a b : List Row) (ha : BallRows a) (hb : BallRows b) : BallRows (a++b) := by
  intro r h
  exact (List.mem_append.mp h).elim (ha r) (hb r)
theorem ballRows_scale (s : Scalar) (a : List Row) (ha : BallRows a) : BallRows (scaleRows s a) := by
  intro r h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact ha r hr
theorem ballRows_singleton (z : Point) (hz : Ball z) (s : Scalar) : BallRows [(s,z)] := by
  intro r h
  have h' : r = (s,z) := by simpa using h
  subst r
  exact hz

theorem star_sub (a b : Scalar) : star (a-b) = star a-star b := by
  change star (a + -b) = star a + -star b
  rw [star_add,star_neg]

theorem star_inv (a : Scalar) : star a⁻¹ = (star a)⁻¹ := NativeGaussianRational.star_inv a

theorem star_pow (a : Scalar) (n : Nat) : star (a^n) = (star a)^n := by
  induction n with
  | zero => simp only [pow_zero,star_one]
  | succ n ih => simp only [pow_succ,star_mul,ih]

theorem overlap_hermitian (z w : Point) : star (overlap z w) = overlap w z := by
  change star (z.1*star w.1+z.2*star w.2) = w.1*star z.1+w.2*star z.2
  rw [star_add,star_mul,star_mul,star_involutive,star_involutive]
  grind

theorem kernel_hermitian (z w : Point) : star (kernel z w) = kernel w z := by
  unfold kernel NativeHyperbolicKernelPositive.kernel
  rw [NativeHyperbolicSeries.native_kernel_eq_inverse,NativeHyperbolicSeries.native_kernel_eq_inverse]
  simp only [NativeHyperbolicSeries.cubicDenominator,star_inv,star_pow,star_sub,star_one,overlap_hermitian]

theorem response_nil (z : Point) : response [] z = 0 := rfl
theorem response_cons (r : Row) (rows : List Row) (z : Point) :
    response (r::rows) z = r.1*kernel z r.2+response rows z := rfl

theorem response_append (a b : List Row) (z : Point) : response (a++b) z = response a z+response b z := by
  induction a with
  | nil => rw [List.nil_append,response_nil]; grind
  | cons r a ih => rw [List.cons_append,response_cons,response_cons,ih]; grind

theorem response_scale (s : Scalar) (rows : List Row) (z : Point) :
    response (scaleRows s rows) z = s*response rows z := by
  induction rows with
  | nil => change (0 : Scalar)=s*0; grind
  | cons r rows ih =>
    change (s*r.1)*kernel z r.2+response (scaleRows s rows) z = s*response (r::rows) z
    rw [ih,response_cons]
    grind

theorem response_singleton (s : Scalar) (w z : Point) : response [(s,w)] z = s*kernel z w := by
  rw [response_cons,response_nil]
  grind

theorem gram_nil_left (rows : List Row) : gram [] rows = 0 := rfl
theorem gram_cons_left (r : Row) (a b : List Row) :
    gram (r::a) b = star r.1*response b r.2+gram a b := rfl

theorem gram_nil_right (rows : List Row) : gram rows [] = 0 := by
  induction rows with
  | nil => rfl
  | cons r rows ih => rw [gram_cons_left,response_nil,ih]; grind

theorem gram_append_left (a b c : List Row) : gram (a++b) c = gram a c+gram b c := by
  induction a with
  | nil => rw [List.nil_append,gram_nil_left]; grind
  | cons r a ih => rw [List.cons_append,gram_cons_left,gram_cons_left,ih]; grind

theorem gram_append_right (a b c : List Row) : gram a (b++c) = gram a b+gram a c := by
  induction a with
  | nil => rw [gram_nil_left,gram_nil_left,gram_nil_left]; grind
  | cons r a ih => rw [gram_cons_left,gram_cons_left,gram_cons_left,response_append,ih]; grind

theorem gram_scale_left (s : Scalar) (a b : List Row) : gram (scaleRows s a) b = star s*gram a b := by
  induction a with
  | nil => change (0 : Scalar)=star s*0; grind
  | cons r a ih =>
    change star (s*r.1)*response b r.2+gram (scaleRows s a) b = star s*gram (r::a) b
    rw [star_mul,ih,gram_cons_left]
    grind

theorem gram_scale_right (s : Scalar) (a b : List Row) : gram a (scaleRows s b) = s*gram a b := by
  induction a with
  | nil => rw [gram_nil_left,gram_nil_left]; grind
  | cons r a ih => rw [gram_cons_left,gram_cons_left,response_scale,ih]; grind

theorem gram_singleton_left (s : Scalar) (z : Point) (rows : List Row) :
    gram [(s,z)] rows = star s*response rows z := by
  rw [gram_cons_left,gram_nil_left]
  grind

theorem gram_singleton_right (s : Scalar) (z : Point) (rows : List Row) :
    gram rows [(s,z)] = s*star (response rows z) := by
  induction rows with
  | nil => rw [gram_nil_left,response_nil,star_zero]; grind
  | cons r rows ih =>
    rw [gram_cons_left,response_singleton,ih,response_cons,star_add,star_mul,kernel_hermitian]
    grind

theorem gram_hermitian (a b : List Row) : star (gram a b) = gram b a := by
  induction a with
  | nil => rw [gram_nil_left,gram_nil_right,star_zero]
  | cons r a ih =>
    rw [gram_cons_left,star_add,star_mul,star_involutive,ih]
    have h : r::a = [r]++a := rfl
    rw [h,gram_append_right]
    exact congrArg (fun q => q+gram b a) (gram_singleton_right r.1 r.2 b).symm

theorem gram_positive (rows : List Row) (hrows : BallRows rows) :
    ∃ e : Rat, 0 ≤ e ∧ gram rows rows = ofRat e :=
  NativeHyperbolicKernelPositive.exact_kernel_positive rows hrows

theorem gram_real (rows : List Row) (hrows : BallRows rows) : (gram rows rows).im = 0 :=
  NativeHyperbolicKernelPositive.exact_gram_real rows hrows

theorem gram_nonnegative (rows : List Row) (hrows : BallRows rows) : 0 ≤ (gram rows rows).re :=
  NativeHyperbolicKernelPositive.exact_gram_nonnegative rows hrows

end Concise.NativeHyperbolicGramAlgebra
