import NativePolarReconstruction
import NativePolarDensity

/-! A finite expression can be read in the marked incidence graph and in
the Gaussian rationals. An inverse node requires a nonzero denominator.
The imaginary mark specifies the orientation of the scalar axis. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Origin Plus Times Opposite Inverse)
open NativeGaussianRational (Scalar)
open NativeCauchyScalars (embed embed_injective)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X} {a b : Scalar}

inductive GaussianTerm where
  | zero
  | one
  | imag
  | neg (u : GaussianTerm)
  | add (u v : GaussianTerm)
  | mul (u v : GaussianTerm)
  | inv (u : GaussianTerm)

namespace GaussianTerm

inductive Value : GaussianTerm → Scalar → Prop where
  | zero : Value .zero 0
  | one : Value .one 1
  | imag : Value .imag NativeGaussianRational.imag
  | neg {u a} : Value u a → Value (.neg u) (-a)
  | add {u v a b} : Value u a → Value v b → Value (.add u v) (a+b)
  | mul {u v a b} : Value u a → Value v b → Value (.mul u v) (a*b)
  | inv {u a} : Value u a → a≠0 → Value (.inv u) a⁻¹

def Draw (Q : X → X → Prop) (e f i : X) : GaussianTerm → X → Prop
  | .zero, z => Origin Q z
  | .one, z => z=e
  | .imag, z => z=i
  | .neg u, z => ∃ x, Draw Q e f i u x ∧ Opposite Q e f x z
  | .add u v, z => ∃ x, Draw Q e f i u x ∧ ∃ y, Draw Q e f i v y ∧ Plus Q e f x y z
  | .mul u v, z => ∃ x, Draw Q e f i u x ∧ ∃ y, Draw Q e f i v y ∧ Times Q e f x y z
  | .inv u, z => ∃ x, Draw Q e f i u x ∧ Inverse Q e f x z

theorem represents (a : Scalar) : ∃ t, Value t a := by
  let P := fun x => ∃ (b : Scalar) (t : GaussianTerm), Value t b ∧ x=embed b
  have h : ScalarGenerators P := by
    refine ⟨⟨_,_,.zero,rfl⟩,⟨_,_,.one,rfl⟩,⟨_,_,.imag,rfl⟩,?_,?_,?_,?_⟩
    · rintro _ _ ⟨_,_,hu,rfl⟩ ⟨_,_,hv,rfl⟩
      exact ⟨_,_,.add hu hv,rfl⟩
    · rintro _ ⟨_,_,hu,rfl⟩
      exact ⟨_,_,.neg hu,rfl⟩
    · rintro _ _ ⟨_,_,hu,rfl⟩ ⟨_,_,hv,rfl⟩
      exact ⟨_,_,.mul hu hv,rfl⟩
    · rintro _ hn ⟨b,_,hu,rfl⟩
      have hb : b≠0 := fun he => hn (congrArg embed he)
      exact ⟨_,_,.inv hu hb,(NativeCauchyScalars.embed_inverse b).symm⟩
  obtain ⟨b,t,ht,he⟩ := h.gaussian a
  exact ⟨t,(embed_injective he).symm ▸ ht⟩

theorem Value.chart {t : GaussianTerm} (h : t.Value a) (C : ChartMap Q) (x : X) :
    Draw Q C.E C.F (C.axisPoint NativeCauchyScalars.imag) t x ↔ x=C.axisPoint (embed a) := by
  induction h generalizing x with
  | zero => exact C.origin x
  | one => exact Iff.rfl
  | imag => exact Iff.rfl
  | neg _ ih =>
    simp only [Draw,ih,exists_eq_left]
    exact C.opposite _ _
  | add _ _ ih jh =>
    simp only [Draw,ih,jh,exists_eq_left]
    exact C.plus _ _ _
  | mul _ _ ih jh =>
    simp only [Draw,ih,jh,exists_eq_left]
    exact C.times _ _ _
  | @inv u b _ hn ih =>
    have hne : embed b≠0 := fun he => hn (embed_injective he)
    simp only [Draw,ih,exists_eq_left,C.inverse,hne,ne_eq,not_false_eq_true,true_and,
      NativeCauchyScalars.embed_inverse]

end GaussianTerm

def Written (Q : X → X → Prop) (e f i : X) (a : Scalar) (x : X) :=
  ∃ t : GaussianTerm, t.Value a ∧ GaussianTerm.Draw Q e f i t x

namespace Written

theorem zero (h : Origin Q x) : Written Q e f i 0 x := ⟨_,.zero,h⟩
theorem one : Written Q e f i 1 e := ⟨_,.one,rfl⟩
theorem imag : Written Q e f i NativeGaussianRational.imag i := ⟨_,.imag,rfl⟩

theorem neg (h : Written Q e f i a x) (p : Opposite Q e f x z) :
    Written Q e f i (-a) z := by
  obtain ⟨_,hu,hx⟩ := h
  exact ⟨_,.neg hu,x,hx,p⟩

theorem add (h : Written Q e f i a x) (k : Written Q e f i b y) (p : Plus Q e f x y z) :
    Written Q e f i (a+b) z := by
  obtain ⟨_,hu,hx⟩ := h
  obtain ⟨_,hv,hy⟩ := k
  exact ⟨_,.add hu hv,x,hx,y,hy,p⟩

theorem mul (h : Written Q e f i a x) (k : Written Q e f i b y) (p : Times Q e f x y z) :
    Written Q e f i (a*b) z := by
  obtain ⟨_,hu,hx⟩ := h
  obtain ⟨_,hv,hy⟩ := k
  exact ⟨_,.mul hu hv,x,hx,y,hy,p⟩

theorem inv (h : Written Q e f i a x) (hn : a≠0) (p : Inverse Q e f x z) :
    Written Q e f i a⁻¹ z := by
  obtain ⟨_,hu,hx⟩ := h
  exact ⟨_,.inv hu hn,x,hx,p⟩

end Written

theorem chart_written (C : ChartMap Q) (a : Scalar) (x : X) :
    Written Q C.E C.F (C.axisPoint NativeCauchyScalars.imag) a x ↔ x=C.axisPoint (embed a) := by
  constructor
  · rintro ⟨_,h,d⟩
    exact (h.chart C x).mp d
  · intro hx
    obtain ⟨t,h⟩ := GaussianTerm.represents a
    exact ⟨t,h,(h.chart C x).mpr hx⟩

#print axioms GaussianTerm.Draw
#print axioms GaussianTerm.represents
#print axioms Written
#print axioms Written.inv
#print axioms chart_written
end Concise.NativeIncidenceDiagram
