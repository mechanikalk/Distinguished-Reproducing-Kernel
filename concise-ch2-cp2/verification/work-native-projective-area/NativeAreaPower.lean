import NativeAreaCompute

/-! Area powers follow paths of unit increments on the point carrier. The comparison with readings needs no uniqueness hypothesis on those paths. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate Pairing AddPoint)
open PencilMoves (zero_axis product_axis gram_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l h q n : X}
variable (p : ReciprocalPanel Q e f i)
include p

variable {A : X → X → X → Prop}

def AreaPower (Q : X → X → Prop) (e f x y z : X) :=
  Radial Q e x ∧ ∀ R : X → X → Prop, (∀ o, Origin Q o → R o e) →
    (∀ j k a b, R j a → AreaSum Q e f j e k → AreaProduct Q e f a x b → R k b) → R y z

structure AreaArithmetic (Q : X → X → Prop) (e f : X) (A : X → X → X → Prop) : Prop where
  plus : Agree (Flow.Evaluate A Projective.plus) (AreaSum Q e f)
  minus : Agree (Flow.Evaluate A Projective.minus) (AreaDifference Q e f)
  times : Agree (Flow.Evaluate A Projective.times) (AreaProduct Q e f)
  powers : Agree (Flow.Evaluate A Projective.exponent) (AreaPower Q e f)
  both : Agree (Flow.Evaluate A Projective.both) (AreaBoth Q e f)
  either : Agree (Flow.Evaluate A Projective.either) (AreaEither Q e f)
  inverse : ∀ x y, Flow.Invert A x y ↔ AreaInverse Q e f x y

theorem area_plus (x y z : X) : Projective.plus Q e x y z ↔ AreaSum Q e f x y z :=
  (p.plus_iff x y z).trans (area_sum_iff p x y z).symm

theorem area_times (x y z : X) : Projective.times Q e x y z ↔ AreaProduct Q e f x y z :=
  (p.times_iff x y z).trans (area_product_iff p x y z).symm

theorem area_minus (x y z : X) : Projective.minus Q e x y z ↔ AreaDifference Q e f x y z :=
  (p.minus_iff x y z).trans (area_difference_iff p x y z).symm

theorem area_power_iff (x y z : X) : AreaPower Q e f x y z ↔ Projective.exponent Q e x y z := by
  constructor
  · exact fun v => ⟨v.1,fun R start step => v.2 R start fun j k a b prev inc mul =>
      step j k a b prev ((area_plus p j e k).mpr inc) ((area_times p a x b).mpr mul)⟩
  · exact fun v => ⟨v.1,fun R start step => v.2 R start fun j k a b prev inc mul =>
      step j k a b prev ((area_plus p j e k).mp inc) ((area_times p a x b).mp mul)⟩

theorem area_power_exists (rx : Radial Q e x) (my : Projective.Mark Q e y) :
    ∃ z, Radial Q e z ∧ AreaPower Q e f x y z := by
  obtain ⟨_,rz,read⟩ := p.exponent_exists rx my
  exact ⟨_,rz,(area_power_iff p _ _ _).mpr read⟩

theorem area_power_value (fresh : NoReturn Q e) (rx : Radial Q e x) (my : Projective.Mark Q e y) :
    AxisValue Q e (AreaPower Q e f x y) := by
  obtain ⟨_,rz,read,one⟩ := p.exponent_value fresh rx my
  exact ⟨_,rz,(area_power_iff p _ _ _).mpr read,fun _ t => one _ ((area_power_iff p _ _ _).mp t)⟩

theorem area_power_unique_iff :
    (∀ x y, Radial Q e x → Projective.Mark Q e y → AxisValue Q e (AreaPower Q e f x y)) ↔
    NoReturn Q e := by
  refine ⟨?_,fun fresh _ _ => area_power_value p fresh⟩
  intro unique
  obtain ⟨o,ho⟩ := p.reflection.origin
  apply (p.return_iff_zero ho).mpr
  intro bad
  obtain ⟨_,_,_,one⟩ := unique o o (zero_axis ho) (.zero ho)
  have first : AreaPower Q e f o o e := ⟨zero_axis ho,fun _ start _ => start _ ho⟩
  have eq := (one _ ((area_power_iff p _ _ _).mpr bad)).trans (one _ first).symm
  exact p.moves.unit_from_reflection p.reflection (eq ▸ ho)

theorem area_power_add (a : AreaPower Q e f x u r) (b : AreaPower Q e f x v s)
    (sum : AreaSum Q e f u v w) (mul : AreaProduct Q e f r s t) : AreaPower Q e f x w t :=
  (area_power_iff p _ _ _).mpr (Direction.power_add p ((area_power_iff p _ _ _).mp a)
    ((area_power_iff p _ _ _).mp b) ((area_plus p _ _ _).mpr sum) ((area_times p _ _ _).mpr mul))

theorem area_power_mul (a : AreaPower Q e f x u r) (b : AreaPower Q e f r v s)
    (mul : AreaProduct Q e f u v w) : AreaPower Q e f x w s :=
  (area_power_iff p _ _ _).mpr (Direction.power_mul p ((area_power_iff p _ _ _).mp a)
    ((area_power_iff p _ _ _).mp b) ((area_times p _ _ _).mpr mul))

theorem area_arithmetic (a : Flow.Arithmetic Q e A) : AreaArithmetic Q e f A := by
  have bits (x : X) : Projective.bit Q e x ↔ AreaBit Q e f x := area_times p x x x
  exact ⟨fun x y z => (a.plus x y z).trans (area_plus p x y z),
    fun x y z => (a.minus x y z).trans (area_minus p x y z),
    fun x y z => (a.times x y z).trans (area_times p x y z),
    fun x y z => (a.powers x y z).trans (area_power_iff p x y z).symm,
    fun x y z => (a.both x y z).trans (and_congr (bits x) (and_congr (bits y) (area_times p x y z))),
    fun x y z => (a.either x y z).trans (and_congr (bits x) (and_congr (bits y)
      (exists_congr fun u => exists_congr fun v => and_congr (area_plus p x y u)
        (and_congr (area_times p x y v) (area_minus p u v z))))),
    fun x y => (a.inverse x y).trans (area_times p x y e)⟩

#print axioms AreaArithmetic.plus
#print axioms AreaArithmetic.minus
#print axioms AreaArithmetic.times
#print axioms AreaArithmetic.powers
#print axioms AreaArithmetic.both
#print axioms AreaArithmetic.either
#print axioms AreaArithmetic.inverse

#print axioms AreaPower
#print axioms AreaArithmetic
#print axioms area_plus
#print axioms area_times
#print axioms area_minus
#print axioms area_power_iff
#print axioms area_power_exists
#print axioms area_power_value
#print axioms area_power_unique_iff
#print axioms area_power_add
#print axioms area_power_mul
#print axioms area_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
