import NativePolarTransportBits
import NativePolarTransportRead
import NativePolarTransportUnique

/-! Separate the division, adjoint and positivity tests from the normalization of the unit. Neither layer presupposes an abelian product. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

structure Scalars (Q : X → X → Prop) (e f o : X) : Prop where
  ring : RingLaws Q e f o
  adjoint : ∀ x, Radial Q e x → AxisValue Q e (Adjoint Q e f x)
  reverse : ∀ x y, Adjoint Q e f x y → Adjoint Q e f y x
  sum : ∀ x y u v z w, Adjoint Q e f x u → Adjoint Q e f y v →
    Plus Q e f x y z → Plus Q e f u v w → Adjoint Q e f z w
  product : ∀ x y u v z w, Adjoint Q e f x u → Adjoint Q e f y v →
    Times Q e f x y z → Times Q e f v u w → Adjoint Q e f z w
  definite : ∀ x y u v r s z, Adjoint Q e f x u → Adjoint Q e f y v →
    Times Q e f x u r → Times Q e f y v s → Plus Q e f r s z →
    Origin Q z → Origin Q x ∧ Origin Q y
  pair : ∀ x y, AxisValue Q e (Projective.pairing Q e x y)
  bits : ∀ x, AreaBit Q e f x ↔ x=o ∨ x=e
  both : ∀ x y z, AreaBit Q e f x → AreaBit Q e f y →
    (AreaBoth Q e f x y z ↔ ((x=o ∨ y=o) ∧ z=o) ∨ (x=e ∧ y=e ∧ z=e))

structure Normalized (Q : X → X → Prop) (e f o : X) : Prop where
  scalars : Scalars Q e f o
  diagonal : ∀ x, ¬ Q x x
  marks : NoReturn Q e
  arithmetic : ∀ x y, Radial Q e x → Radial Q e y →
    AxisValue Q e (AreaSum Q e f x y) ∧ AxisValue Q e (AreaDifference Q e f x y) ∧
    AxisValue Q e (AreaProduct Q e f x y)
  powers : ∀ x y, Radial Q e x → Mark Q e y → AxisValue Q e (AreaPower Q e f x y)
  either : ∀ x y z, AreaBit Q e f x → AreaBit Q e f y →
    (AreaEither Q e f x y z ↔ (x=o ∧ y=o ∧ z=o) ∨ ((x=e ∨ y=e) ∧ z=e))
  gram : ∀ s x y q t, GramAreas Q e f s x y q t ↔ metric Q e s x y q t
  proportion : ∀ s x y q t, Measure Q e s x y q t ↔ metric Q e s x y q t
  readings : ∀ x y, ∃ q t, GramAreas Q e f true x y q t ∧
    ∀ u v, GramAreas Q e f true x y u v → u=q ∧ v=t

theorem scalars (p : Spine Q e f o) : Scalars Q e f o :=
  ⟨p.ring,fun _ => adjoint_value p,fun _ _ => Adjoint.reverse p,
    fun _ _ _ _ _ _ => Adjoint.add p,fun _ _ _ _ _ _ => Adjoint.product p,
    fun _ _ _ _ _ _ _ => anisotropic p,pair_value p,fun _ => area_bit_iff p,
    fun _ _ _ => area_both_iff p⟩

theorem normalized (p : Spine Q e f o) (a : Anchor Q e) : Normalized Q e f o :=
  ⟨scalars p,clean p a,no_return p a,fun _ _ => direct_area_operations p a,
    fun _ _ => direct_area_power_value p a,fun _ _ _ => area_either_iff p a,
    direct_gram p a,measure_direct p a,gram_values p a⟩

#print axioms Scalars
#print axioms Normalized
#print axioms scalars
#print axioms normalized
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
