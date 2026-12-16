import NativeHomogeneousSelect
import NativeHomogeneousArithmetic

/-! The operations recovered from either complete comparison graph agree
pointwise with the shear constructions. The second metric agrees on
its own domain, without a totality premise for the other sign. -/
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


structure ShearDecoder (A : X → X → X → Prop) (Q : X → X → Prop) (e f o : X) : Prop where
  plus : Agree (ReadAntipode A Projective.plus) (StripSum Q e f)
  minus : Agree (ReadAntipode A Projective.minus) (StripDifference Q e f)
  times : Agree (ReadAntipode A Projective.times) (StripProduct Q e f)
  powers : Agree (ReadAntipode A Projective.exponent) (StripPower Q e f)
  both : Agree (ReadAntipode A Projective.both) (StripBoth Q e f)
  either : Agree (ReadAntipode A Projective.either) (StripEither Q e f)
  inverse : ∀ x y, InvertAntipode A x y ↔ StripInverse Q e f x y
  compact : ∀ x y q t, TableMetric A true x y q t ↔ ShearMeasure Q e f o x y q t
  opposite : ∀ x y q t, TableMetric A false x y q t ↔ ShearOpposite Q e f o x y q t

theorem shear_decoder (g : MeasuredPlane Q e f o) (r : ShearGraph Q e f o A) :
    ShearDecoder A Q e f o := by
  have d := measured_iff.mp g
  have h := d.1.geometry
  have p := h.spine
  have c : Abelian Q e f := (dilation_abelian p h.anchor).mp d.2
  have v := (shear_graph p h.anchor c).mp r
  have k := antipode_decoder h v
  have s := shear_arithmetic p h.anchor c
  have add (x y z : X) := (s.plus x y z).trans (p.incidence.projective_plus p.moves x y z).symm
  have sub (x y z : X) := (s.minus x y z).trans (p.incidence.projective_plus p.moves y z x).symm
  have mul (x y z : X) := (s.times x y z).trans (p.incidence.projective_times p.moves x y z).symm
  have bit (x : X) : StripBit Q e f x ↔ Projective.bit Q e x := mul x x x
  exact ⟨raw_read h v _ _ (k.contact.plus e) add,
    raw_read h v _ _ (k.contact.minus e) sub,
    raw_read h v _ _ (k.contact.times e) mul,
    raw_read h v _ _ (k.contact.exponent e) s.powers,
    raw_read h v _ _ (k.contact.both e) (fun x y z =>
      and_congr (bit x) (and_congr (bit y) (mul x y z))),
    raw_read h v _ _ (k.contact.either e) (fun x y z =>
      and_congr (bit x) (and_congr (bit y) (exists_congr fun u => exists_congr fun w =>
        and_congr (add x y u) (and_congr (mul x y w) (sub u w z))))),
    fun x y => (k.inverse x y).trans ((h.arithmetic.times x y e).trans (s.inverse x y).symm),
    fun x y q t => (k.compact x y q t).trans (shear_measure p h.anchor c x y q t).symm,
    fun x y q t => (k.opposite x y q t).trans (shear_opposite p h.anchor c x y q t).symm⟩

#print axioms ShearDecoder
#print axioms shear_decoder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
