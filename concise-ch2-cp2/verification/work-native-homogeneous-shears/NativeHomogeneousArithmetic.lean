import NativeHomogeneousStrip

/-! Strip compares a pair of columns with one axial output and the
second frame column. Products use perpendicular inputs. The two
comparison columns for addition and subtraction differ in one entry.
All iterates and truth values are points of the same carrier. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


def StripProduct (Q : X → X → Prop) (e f x y z : X) :=
  ∃ o u v, Origin Q o ∧ Grid Q e f x o u ∧ Grid Q e f o y v ∧ Strip Q e f u v z

def StripSum (Q : X → X → Prop) (e f x y z : X) :=
  ∃ n u v, Q n e ∧ Grid Q e f x y u ∧ Grid Q e f n e v ∧ Strip Q e f u v z

def StripDifference (Q : X → X → Prop) (e f x y z : X) :=
  ∃ u v, Grid Q e f x y u ∧ Grid Q e f e e v ∧ Strip Q e f u v z

def StripInverse (Q : X → X → Prop) (e f x y : X) := StripProduct Q e f x y e

def StripBit (Q : X → X → Prop) (e f x : X) := StripProduct Q e f x x x

def StripBoth (Q : X → X → Prop) (e f x y z : X) :=
  StripBit Q e f x ∧ StripBit Q e f y ∧ StripProduct Q e f x y z

def StripEither (Q : X → X → Prop) (e f x y z : X) :=
  StripBit Q e f x ∧ StripBit Q e f y ∧
    ∃ a b, StripSum Q e f x y a ∧ StripProduct Q e f x y b ∧ StripDifference Q e f a b z

def StripPower (Q : X → X → Prop) (e f x y z : X) :=
  Radial Q e x ∧ ∀ R : X → X → Prop, (∀ o, Origin Q o → R o e) →
    (∀ j k a b, R j a → StripSum Q e f j e k → StripProduct Q e f a x b → R k b) → R y z

structure ShearArithmetic (Q : X → X → Prop) (e f : X) : Prop where
  plus : Agree (StripSum Q e f) (Plus Q e f)
  minus : Agree (StripDifference Q e f) (Difference Q e f)
  times : Agree (StripProduct Q e f) (Times Q e f)
  inverse : ∀ x y, StripInverse Q e f x y ↔ Inverse Q e f x y
  powers : Agree (StripPower Q e f) (Projective.exponent Q e)
  bit : ∀ x, StripBit Q e f x ↔ Bit Q e x
  both : Agree (StripBoth Q e f) (Both Q e f)
  either : Agree (StripEither Q e f) (EitherBit Q e f)
  values : ∀ {x y}, Radial Q e x → Radial Q e y →
    AxisValue Q e (StripSum Q e f x y) ∧ AxisValue Q e (StripDifference Q e f x y) ∧
      AxisValue Q e (StripProduct Q e f x y)
  iterate : ∀ {x y}, Radial Q e x → Mark Q e y → AxisValue Q e (StripPower Q e f x y)
  reciprocals : ∀ {x}, Radial Q e x → ¬ Origin Q x →
    ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ StripInverse Q e f x y ∧ StripInverse Q e f y x ∧
      ∀ z, StripInverse Q e f x z ∨ StripInverse Q e f z x → z=y

theorem strip_product_area (p : Spine Q e f o) (c : Abelian Q e f) :
    Agree (StripProduct Q e f) (AreaProduct Q e f) :=
  fun _ _ z => exists_congr fun _ => exists_congr fun u => exists_congr fun v =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (strip_iff p c u v z)))

theorem strip_sum_area (p : Spine Q e f o) (c : Abelian Q e f) :
    Agree (StripSum Q e f) (AreaSum Q e f) :=
  fun _ _ z => exists_congr fun _ => exists_congr fun u => exists_congr fun v =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (strip_iff p c u v z)))

theorem strip_difference_area (p : Spine Q e f o) (c : Abelian Q e f) :
    Agree (StripDifference Q e f) (AreaDifference Q e f) :=
  fun _ _ z => exists_congr fun u => exists_congr fun v =>
    and_congr Iff.rfl (and_congr Iff.rfl (strip_iff p c u v z))

theorem strip_power_area (p : Spine Q e f o) (c : Abelian Q e f) :
    Agree (StripPower Q e f) (AreaPower Q e f) := by
  intro x y z
  constructor
  · exact fun g => ⟨g.1,fun R init step => g.2 R init fun j k a b prev inc mul =>
      step j k a b prev ((strip_sum_area p c j e k).mp inc) ((strip_product_area p c a x b).mp mul)⟩
  exact fun g => ⟨g.1,fun R init step => g.2 R init fun j k a b prev inc mul =>
    step j k a b prev ((strip_sum_area p c j e k).mpr inc) ((strip_product_area p c a x b).mpr mul)⟩

theorem shear_arithmetic (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) :
    ShearArithmetic Q e f := by
  have add (x y z : X) := (strip_sum_area p c x y z).trans (Polar.area_sum_iff p a x y z)
  have sub (x y z : X) := (strip_difference_area p c x y z).trans (Polar.area_difference_iff p x y z)
  have mul (x y z : X) := (strip_product_area p c x y z).trans (Polar.area_product_iff p x y z)
  have bit (x : X) : StripBit Q e f x ↔ Bit Q e x :=
    (strip_product_area p c x x x).trans ((Polar.area_bit_iff p).trans
      (or_congr ⟨fun g => g.symm ▸ p.origin,fun g => p.pin g⟩ Iff.rfl))
  have transfer {P R : X → Prop} (s : ∀ z, P z ↔ R z) (v : AxisValue Q e R) :
      AxisValue Q e P := by
    obtain ⟨_,r,g,u⟩ := v
    exact ⟨_,r,(s _).mpr g,fun _ h => u _ ((s _).mp h)⟩
  refine ⟨add,sub,mul,fun x y => mul x y e,
    fun x y z => (strip_power_area p c x y z).trans (Polar.area_power_iff p a x y z),bit,
    fun x y z => and_congr (bit x) (and_congr (bit y) (mul x y z)),
    fun x y z => and_congr (bit x) (and_congr (bit y) (exists_congr fun u =>
      exists_congr fun v => and_congr (add x y u) (and_congr (mul x y v) (sub u v z)))),?_,?_,?_⟩
  · intro x y rx ry
    obtain ⟨s,d,t⟩ := direct_area_operations p a rx ry
    exact ⟨transfer (strip_sum_area p c x y) s,transfer (strip_difference_area p c x y) d,
      transfer (strip_product_area p c x y) t⟩
  · intro x y rx my
    exact transfer (strip_power_area p c x y) (direct_area_power_value p a rx my)
  intro x rx nx
  obtain ⟨y,ry,ny,xy,yx,u⟩ := p.two_sided_inverse rx nx
  exact ⟨y,ry,ny,(mul _ _ _).mpr xy,(mul _ _ _).mpr yx,
    fun z g => u z (g.imp (mul _ _ _).mp (mul _ _ _).mp)⟩

#print axioms StripProduct
#print axioms StripSum
#print axioms StripDifference
#print axioms StripInverse
#print axioms StripBit
#print axioms StripBoth
#print axioms StripEither
#print axioms StripPower
#print axioms ShearArithmetic
#print axioms strip_product_area
#print axioms strip_sum_area
#print axioms strip_difference_area
#print axioms strip_power_area
#print axioms shear_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
