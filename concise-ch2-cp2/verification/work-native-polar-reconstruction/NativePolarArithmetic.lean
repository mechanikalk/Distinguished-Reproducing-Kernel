import NativePolarRecognition

/-! The scalar laws use incidence graphs and equality of points.
The exponent of Power is a natural number. The gate tables only use
the origin and the first point of the frame. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Radial Origin Plus Times Difference Opposite Conjugate
  Power Both EitherBit)
open NativeCompletedScalarAlgebra
open NativeRelationSelection (orthogonal)
variable {X : Type} {Q : X → X → Prop}

/-- There is a radial output and it is unique among all points. -/
def AxisValue (Q : X → X → Prop) (e : X) (P : X → Prop) :=
  ∃ z, Radial Q e z ∧ P z ∧ ∀ w, P w → w=z

structure ArithmeticLaws (Q : X → X → Prop) (e f : X) : Prop where
  zero : ∃ o, Origin Q o ∧ Radial Q e o ∧ o≠e ∧ ∀ z, Origin Q z → z=o
  one : Radial Q e e
  plus : ∀ x y, Radial Q e x → Radial Q e y → AxisValue Q e (Plus Q e f x y)
  times : ∀ x y, Radial Q e x → Radial Q e y → AxisValue Q e (Times Q e f x y)
  difference : ∀ x y, Radial Q e x → Radial Q e y → AxisValue Q e (Difference Q e f x y)
  opposite : ∀ x, Radial Q e x → AxisValue Q e (Opposite Q e f x)
  conjugate : ∀ x, Radial Q e x → AxisValue Q e (Conjugate Q e f x)
  power : ∀ x n, Radial Q e x → AxisValue Q e (Power Q e f x n)
  identities : ∀ o x, Origin Q o → Radial Q e x →
    Plus Q e f x o x ∧ Times Q e f x e x ∧ Times Q e f x o o
  commutative : ∀ x y t, Radial Q e x → Radial Q e y →
    (Plus Q e f x y t ↔ Plus Q e f y x t) ∧ (Times Q e f x y t ↔ Times Q e f y x t)
  plus_assoc : ∀ x y z s r t, Radial Q e x → Radial Q e y → Radial Q e z →
    Plus Q e f x y s → Plus Q e f y z r → (Plus Q e f s z t ↔ Plus Q e f x r t)
  times_assoc : ∀ x y z s r t, Radial Q e x → Radial Q e y → Radial Q e z →
    Times Q e f x y s → Times Q e f y z r → (Times Q e f s z t ↔ Times Q e f x r t)
  distributive : ∀ x y z s p q t, Radial Q e x → Radial Q e y → Radial Q e z →
    Plus Q e f y z s → Times Q e f x y p → Times Q e f x z q →
    (Times Q e f x s t ↔ Plus Q e f p q t)
  subtract : ∀ x y n z, Radial Q e x → Radial Q e y → Opposite Q e f y n →
    (Difference Q e f x y z ↔ Plus Q e f x n z)
  involution : ∀ x y, Conjugate Q e f x y → Conjugate Q e f y x
  conjugate_ops : ∀ x y z a b c, Conjugate Q e f x a → Conjugate Q e f y b →
    Conjugate Q e f z c →
    (Plus Q e f x y z ↔ Plus Q e f a b c) ∧ (Times Q e f x y z ↔ Times Q e f a b c)
  truth : ∀ o, Origin Q o → ∀ z,
    (Both Q e f o o z ↔ z=o) ∧ (Both Q e f o e z ↔ z=o) ∧
    (Both Q e f e o z ↔ z=o) ∧ (Both Q e f e e z ↔ z=e) ∧
    (EitherBit Q e f o o z ↔ z=o) ∧ (EitherBit Q e f o e z ↔ z=e) ∧
    (EitherBit Q e f e o z ↔ z=e) ∧ (EitherBit Q e f e e z ↔ z=e)

private theorem axis_result (C : ChartMap Q) (a : Scalar) {P : X → Prop}
    (h : ∀ z, P z ↔ z=C.axisPoint a) : AxisValue Q C.E P :=
  ⟨_,C.on_axis a,(h _).mpr rfl,fun w => (h w).mp⟩

private theorem star_eq_iff (a b : Scalar) : star a=star b ↔ a=b :=
  ⟨fun h => (star_involutive a).symm.trans ((congrArg star h).trans (star_involutive b)),
   congrArg star⟩

private theorem arithmetic_at_chart (C : ChartMap Q) : ArithmeticLaws Q C.E C.F := by
  refine ⟨⟨_,(C.origin _).mpr rfl,C.on_axis 0,
    fun h => zero_ne_one ((C.axis_eq 0 1).mp h),fun z => (C.origin z).mp⟩,
    C.on_axis 1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨a,rfl⟩ := (C.axis x).mp hx
    obtain ⟨b,rfl⟩ := (C.axis y).mp hy
    exact axis_result C _ (C.plus a b)
  · intro x y hx hy
    obtain ⟨a,rfl⟩ := (C.axis x).mp hx
    obtain ⟨b,rfl⟩ := (C.axis y).mp hy
    exact axis_result C _ (C.times a b)
  · intro x y hx hy
    obtain ⟨a,rfl⟩ := (C.axis x).mp hx
    obtain ⟨b,rfl⟩ := (C.axis y).mp hy
    exact axis_result C _ (C.difference a b)
  · intro x hx
    obtain ⟨a,rfl⟩ := (C.axis x).mp hx
    exact axis_result C _ (C.opposite a)
  · intro x hx
    obtain ⟨a,rfl⟩ := (C.axis x).mp hx
    exact axis_result C _ (C.conjugate a)
  · intro x n hx
    obtain ⟨a,rfl⟩ := (C.axis x).mp hx
    exact axis_result C _ (C.power a n)
  · intro o x ho hx
    obtain rfl := (C.origin _).mp ho
    obtain ⟨a,rfl⟩ := (C.axis x).mp hx
    exact ⟨(C.plus _ _ _).mpr ((C.axis_eq _ _).mpr (by grind only)),
      (C.times a 1 _).mpr ((C.axis_eq _ _).mpr (by grind only)),
      (C.times _ _ _).mpr ((C.axis_eq _ _).mpr (by grind only))⟩
  · intro x y t hx hy
    obtain ⟨a,rfl⟩ := (C.axis x).mp hx
    obtain ⟨b,rfl⟩ := (C.axis y).mp hy
    rw [C.plus,C.plus,C.times,C.times,show a+b=b+a by grind only,show a*b=b*a by grind only]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · intro x y z s r t hx hy hz hs hr
    obtain ⟨a,rfl⟩ := (C.axis x).mp hx
    obtain ⟨b,rfl⟩ := (C.axis y).mp hy
    obtain ⟨c,rfl⟩ := (C.axis z).mp hz
    rw [(C.plus _ _ _).mp hs,(C.plus _ _ _).mp hr,C.plus,C.plus,
      show a+b+c=a+(b+c) by grind only]
  · intro x y z s r t hx hy hz hs hr
    obtain ⟨a,rfl⟩ := (C.axis x).mp hx
    obtain ⟨b,rfl⟩ := (C.axis y).mp hy
    obtain ⟨c,rfl⟩ := (C.axis z).mp hz
    rw [(C.times _ _ _).mp hs,(C.times _ _ _).mp hr,C.times,C.times,
      show a*b*c=a*(b*c) by grind only]
  · intro x y z s p q t hx hy hz hs hp hq
    obtain ⟨a,rfl⟩ := (C.axis x).mp hx
    obtain ⟨b,rfl⟩ := (C.axis y).mp hy
    obtain ⟨c,rfl⟩ := (C.axis z).mp hz
    rw [(C.plus _ _ _).mp hs,(C.times _ _ _).mp hp,(C.times _ _ _).mp hq,C.times,C.plus,
      show a*(b+c)=a*b+a*c by grind only]
  · intro x y n z hx hy hn
    obtain ⟨a,rfl⟩ := (C.axis x).mp hx
    obtain ⟨b,rfl⟩ := (C.axis y).mp hy
    rw [(C.opposite _ _).mp hn,C.difference,C.plus,show a-b=a+(-b) by grind only]
  · intro x y h
    obtain ⟨a,rfl⟩ := (C.axis x).mp h.1
    rw [(C.conjugate _ _).mp h,C.conjugate,star_involutive]
  · intro x y z u v w hu hv hw
    obtain ⟨a,rfl⟩ := (C.axis x).mp hu.1
    obtain ⟨b,rfl⟩ := (C.axis y).mp hv.1
    obtain ⟨c,rfl⟩ := (C.axis z).mp hw.1
    rw [(C.conjugate _ _).mp hu,(C.conjugate _ _).mp hv,(C.conjugate _ _).mp hw,
      C.plus,C.plus,C.times,C.times,← star_add,← star_mul]
    simp only [C.axis_eq, star_eq_iff, iff_self, and_self]
  · intro o ho z
    rw [(C.origin _).mp ho]
    exact ⟨C.both false false z,C.both false true z,C.both true false z,C.both true true z,
      C.eitherBit false false z,C.eitherBit false true z,C.eitherBit true false z,
      C.eitherBit true true z⟩

theorem polar_arithmetic (l : Relabel (@orthogonal 2) Q) {e f : X} (h : Frame Q e f) :
    ArithmeticLaws Q e f := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  exact arithmetic_at_chart C

#print axioms ArithmeticLaws
#print axioms polar_arithmetic
end Concise.NativeIncidenceDiagram
