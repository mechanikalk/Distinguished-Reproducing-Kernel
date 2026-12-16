import NativeAntipodeTest

/-! Recover both projective measurements and scalar arithmetic from either graph through the detected pairs. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def ReadAntipode (A : X → X → X → Prop)
    (op : (X → X → Prop) → X → X → X → X → X → X → Prop) (x y z : X) :=
  ∃ r s, TestPair A r s ∧ CutRead A r s op x y z

def InvertAntipode (A : X → X → X → Prop) (x y : X) :=
  ∃ r s, TestPair A r s ∧ CutInverse A r s x y

def OppositeAntipode (A : X → X → X → Prop) (x y q t : X) :=
  ∃ r s, TestPair A r s ∧ CutOpposite A r s x y q t

structure AntipodeArithmetic (A : X → X → X → Prop) (Q : X → X → Prop) (e f o : X) : Prop where
  contact : Equivalent (Detected A) Q
  unit : ∀ a, (∃ r s, TestPair A r s ∧ CutUnit A r s a) ↔ a=e
  zero : ∀ a, TableCentre A a ↔ a=o
  quadrance : Agree (ReadAntipode A RowQuadrance) (RowQuadrance Q e f o)
  spread : Agree (ReadAntipode A RowSpread) (RowSpread Q e f o)
  opposite : ∀ x y q t, OppositeAntipode A x y q t ↔ OppositeMeasure Q e f o x y q t
  plus : Agree (ReadAntipode A FactorPlus) (FactorPlus Q e f o)
  minus : Agree (ReadAntipode A FactorMinus) (FactorMinus Q e f o)
  times : Agree (ReadAntipode A FactorTimes) (FactorTimes Q e f o)
  powers : Agree (ReadAntipode A FactorPower) (FactorPower Q e f o)
  both : Agree (ReadAntipode A FactorBoth) (FactorBoth Q e f o)
  either : Agree (ReadAntipode A FactorEither) (FactorEither Q e f o)
  inverse : ∀ x y, InvertAntipode A x y ↔ FactorTimes Q e f o x y e
  unique : ∀ x, Radial Q e x → ¬ Origin Q x →
    ∃ y, InvertAntipode A x y ∧ InvertAntipode A y x ∧
      ∀ z, InvertAntipode A x z ∨ InvertAntipode A z x → z=y


theorem antipode_decoder (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A) :
     AntipodeArithmetic A Q e f o := by
  obtain ⟨r,s,c⟩ := test_pair_exists h v
  have read := fun x y (l : TestPair A x y) => cut_arithmetic h v ((test_iff h v x y).mp l).2
  have unit (a : X) : (∃ x y, TestPair A x y ∧ CutUnit A x y a) ↔ a=e :=
    ⟨fun ⟨_,_,l,k⟩ => (cut_marks h v ((test_iff h v _ _).mp l).2 a).1.mp k,
     fun k => ⟨r,s,c,(cut_marks h v ((test_iff h v _ _).mp c).2 a).1.mpr k⟩⟩
  have d := read r s c
  have get {op : (X → X → Prop) → X → X → X → X → X → X → Prop}
      (u : ∀ {r s}, CutArithmetic A r s Q e f o → Agree (CutRead A r s op) (op Q e f o)) :
      Agree (ReadAntipode A op) (op Q e f o) :=
    fun x y z => ⟨fun ⟨_,_,l,t⟩ => (u (read _ _ l) x y z).mp t,
      fun t => ⟨_,_,c,(u d _ _ _).mpr t⟩⟩
  have inv (x y : X) : InvertAntipode A x y ↔ FactorTimes Q e f o x y e :=
    ⟨fun ⟨_,_,l,t⟩ => ((read _ _ l).inverse x y).mp t,
     fun t => ⟨_,_,c,(d.inverse x y).mpr t⟩⟩
  refine ⟨detected_exact h v,unit,centre_iff h v,get (fun b => b.quadrance),get (fun b => b.spread),
    fun x y q t => ⟨fun ⟨_,_,l,w⟩ => ((read _ _ l).opposite x y q t).mp w,
      fun w => ⟨_,_,c,(d.opposite _ _ _ _).mpr w⟩⟩,
    get (fun b => b.plus),get (fun b => b.minus),get (fun b => b.times),get (fun b => b.powers),
    get (fun b => b.both),get (fun b => b.either),inv,?_⟩
  intro x rx nx
  obtain ⟨_,_,_,a,b,u⟩ := h.arithmetic.inverse x rx nx
  exact ⟨_,(inv _ _).mpr a,(inv _ _).mpr b,fun z k => u z (k.imp (inv _ _).mp (inv _ _).mp)⟩

#print axioms ReadAntipode
#print axioms InvertAntipode
#print axioms OppositeAntipode
#print axioms AntipodeArithmetic
#print axioms antipode_decoder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
