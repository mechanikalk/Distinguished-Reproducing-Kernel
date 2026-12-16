import NativeAntipodeTest

/-! The formulas for the measurements, arithmetic and inverse use only the observed table. Comparing them with a presentation is a theorem. -/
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

def TableOne (A : X → X → X → Prop) (a : X) :=
  ∃ r s, TestPair A r s ∧ CutUnit A r s a

def ReadAntipode (A : X → X → X → Prop)
    (op : (X → X → Prop) → X → X → X → X → Prop) (x y z : X) :=
  ∃ b, TableOne A b ∧ op (Detected A) b x y z

def InvertAntipode (A : X → X → X → Prop) (x y : X) :=
  ∃ b, TableOne A b ∧ Projective.times (Detected A) b x y b

def TableMetric (A : X → X → X → Prop) (sign : Bool) (x y q t : X) :=
  ∃ b, TableOne A b ∧ Projective.metric (Detected A) b sign x y q t

structure AntipodeArithmetic (A : X → X → X → Prop) (Q : X → X → Prop) (e f o : X) : Prop where
  contact : Equivalent (Detected A) Q
  unit : ∀ a, TableOne A a ↔ a=e
  zero : ∀ a, TableCentre A a ↔ a=o
  quadrance : Agree (ReadAntipode A (fun P b => quadrance P b true)) (RowQuadrance Q e f o)
  spread : Agree (ReadAntipode A (fun P b => spread P b true)) (RowSpread Q e f o)
  compact : ∀ x y q t, TableMetric A true x y q t ↔ RowMeasure Q e f o x y q t
  opposite : ∀ x y q t, TableMetric A false x y q t ↔ OppositeMeasure Q e f o x y q t
  plus : Agree (ReadAntipode A Projective.plus) (FactorPlus Q e f o)
  minus : Agree (ReadAntipode A Projective.minus) (FactorMinus Q e f o)
  times : Agree (ReadAntipode A Projective.times) (FactorTimes Q e f o)
  powers : Agree (ReadAntipode A Projective.exponent) (FactorPower Q e f o)
  both : Agree (ReadAntipode A Projective.both) (FactorBoth Q e f o)
  either : Agree (ReadAntipode A Projective.either) (FactorEither Q e f o)
  inverse : ∀ x y, InvertAntipode A x y ↔ FactorTimes Q e f o x y e
  unique : ∀ x, Radial Q e x → ¬ Origin Q x →
    ∃ y, InvertAntipode A x y ∧ InvertAntipode A y x ∧
      ∀ z, InvertAntipode A x z ∨ InvertAntipode A z x → z=y



theorem table_one (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A) (a : X) :
    TableOne A a ↔ a=e := by
  obtain ⟨r,s,c⟩ := test_pair_exists h v
  exact ⟨fun ⟨_,_,l,k⟩ => (cut_marks h v ((test_iff h v _ _).mp l).2 a).1.mp k,
    fun k => ⟨r,s,c,(cut_marks h v ((test_iff h v _ _).mp c).2 a).1.mpr k⟩⟩

theorem raw_read (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (op : (X → X → Prop) → X → X → X → X → Prop) (val : X → X → X → Prop)
    (g : Agree (op (Detected A) e) (op Q e)) (d : Agree val (op Q e)) :
    Agree (ReadAntipode A op) val := by
  intro x y z
  have r := (g x y z).trans (d x y z).symm
  refine ⟨?_,fun t => ⟨e,(table_one h v _).mpr rfl,r.mpr t⟩⟩
  rintro ⟨_,b,t⟩
  exact r.mp ((table_one h v _).mp b ▸ t)

theorem raw_metric (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (sign : Bool) (x y q t : X) : TableMetric A sign x y q t ↔ Projective.metric Q e sign x y q t := by
  have d := (detected_exact h v).metric e sign x y q t
  refine ⟨?_,fun r => ⟨e,(table_one h v _).mpr rfl,d.mpr r⟩⟩
  rintro ⟨_,b,r⟩
  exact d.mp ((table_one h v _).mp b ▸ r)

theorem antipode_decoder (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A) :
    AntipodeArithmetic A Q e f o := by
  have d := detected_exact h v
  have p := h.spine
  have a := h.arithmetic
  have mul := raw_read h v Projective.times (FactorTimes Q e f o) (d.times e)
    (fun x y z => (factor_mul h.sample x y z).trans (centre_mul p _ _ _))
  have inv (x y : X) : InvertAntipode A x y ↔ FactorTimes Q e f o x y e := by
    constructor
    · rintro ⟨b,l,r⟩
      obtain rfl := (table_one h v b).mp l
      exact (mul _ _ _).mp ⟨_,l,r⟩
    intro t
    obtain ⟨b,l,r⟩ := (mul _ _ _).mpr t
    exact ⟨_,l,((table_one h v b).mp l).symm ▸ r⟩
  refine ⟨d,table_one h v,centre_iff h v,
    raw_read h v _ _ (d.quadrance e true) (fun x y z => exists_congr fun _ => a.compact x y z _),
    raw_read h v _ _ (d.spread e true) (fun x y z => exists_congr fun _ => a.compact x y _ z),
    fun x y q t => (raw_metric h v true x y q t).trans (a.compact x y q t).symm,
    fun x y q t => (raw_metric h v false x y q t).trans (a.opposite x y q t).symm,
    raw_read h v _ _ (d.plus e) (fun x y z => (a.plus x y z).trans (shift_add p _ _ _)),
    raw_read h v _ _ (d.minus e) (fun x y z => (a.minus x y z).trans (motion_minus p _ _ _)),
    mul,raw_read h v _ _ (d.exponent e) (fun x y z => (a.powers x y z).trans (motion_power p _ _ _)),
    raw_read h v _ _ (d.both e) (fun x y z => (a.both x y z).trans (motion_both p _ _ _)),
    raw_read h v _ _ (d.either e) (fun x y z => (a.either x y z).trans (motion_either p _ _ _)),inv,?_⟩
  intro x rx nx
  obtain ⟨_,_,_,l,b,u⟩ := a.inverse x rx nx
  exact ⟨_,(inv _ _).mpr l,(inv _ _).mpr b,fun z k => u z (k.imp (inv _ _).mp (inv _ _).mp)⟩

#print axioms TableOne
#print axioms ReadAntipode
#print axioms InvertAntipode
#print axioms TableMetric
#print axioms AntipodeArithmetic
#print axioms table_one
#print axioms raw_read
#print axioms raw_metric
#print axioms antipode_decoder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
