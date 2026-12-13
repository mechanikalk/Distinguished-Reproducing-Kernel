import NativePairedActionsArithmetic

/-! All ratios and the arithmetic are invariant under changes of labels and transverse direction preserving the incidence and the frame conditions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (d : Frame K e f o) (l : Frame L e g o)
    (s : Equivalent (KernelEdges K) (KernelEdges L))
include d l s

theorem Frame.same_ratios (x y q t : X) :
    Ratios K e f o x y q t ↔ Ratios L e g o x y q t := by
  have m (a b c : X) : Apply K e o a b c ↔ Apply L e o a b c :=
    (d.operations.times _ _ _).trans ((s.times e a b c).trans (l.operations.times _ _ _).symm)
  have h (a b c : X) : ShiftedTest K e f o a b c ↔ ShiftedTest L e g o a b c :=
    (d.shifted_test _ _ _).trans ((s.form e true a b c).trans (l.shifted_test _ _ _).symm)
  have j (a b : X) : Test K e o e a b ↔ Test L e o e a b :=
    d.test_iff.trans ((s.pairing e e a b).trans l.test_iff.symm)
  exact exists_congr fun _ => and_congr
    (exists_congr fun _ => and_congr (h _ _ _) (exists_congr fun _ =>
      and_congr (h _ _ _) (m _ _ _))) (exists_congr fun _ => and_congr (m _ _ _)
        (exists_congr fun _ => and_congr (h _ _ _) (exists_congr fun _ => and_congr (j _ _)
          (exists_congr fun _ => and_congr (m _ _ _) (and_congr (m _ _ _)
            (d.step.trans ((join_under s).trans l.step.symm)))))))

theorem Frame.same_projections :
    Projected K e f o A ↔ Projected L e g o A := by
  have m := d.same_ratios l s
  constructor
  · exact fun v => v.imp (fun h x y q => (h x y q).trans (exists_congr fun t => m x y q t))
      (fun h x y t => (h x y t).trans (exists_congr fun q => m x y q t))
  · exact fun v => v.imp (fun h x y q => (h x y q).trans (exists_congr fun t => (m x y q t).symm))
      (fun h x y t => (h x y t).trans (exists_congr fun q => (m x y q t).symm))

theorem Frame.same_calculations (h : Calculates L e g o A) : Calculates K e f o A := by
  obtain ⟨A',B',C',D',E',F',G'⟩ := h
  exact ⟨
    fun x y z => (A' x y z).trans ((l.operations.plus x y z).trans
      ((s.plus e x y z).symm.trans (d.operations.plus x y z).symm)),
    fun x y z => (B' x y z).trans ((l.operations.minus x y z).trans
      ((s.minus e x y z).symm.trans (d.operations.minus x y z).symm)),
    fun x y z => (C' x y z).trans ((l.operations.times x y z).trans
      ((s.times e x y z).symm.trans (d.operations.times x y z).symm)),
    fun x y z => (D' x y z).trans ((l.operations.powers x y z).trans
      ((s.exponent e x y z).symm.trans (d.operations.powers x y z).symm)),
    fun x y z => (E' x y z).trans ((l.operations.both x y z).trans
      ((s.both e x y z).symm.trans (d.operations.both x y z).symm)),
    fun x y z => (F' x y z).trans ((l.operations.either x y z).trans
      ((s.either e x y z).symm.trans (d.operations.either x y z).symm)),
    fun x y => (G' x y).trans ((l.operations.inverse x y).trans
      ((s.inverse e x y).symm.trans (d.operations.inverse x y).symm))⟩

#print axioms Frame.same_ratios
#print axioms Frame.same_projections
#print axioms Frame.same_calculations
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
