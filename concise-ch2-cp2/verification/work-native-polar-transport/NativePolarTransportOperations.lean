import NativePolarTransportGram

/-! The area against the negative unit column is an addition test.
The same computation with the unit gives subtraction. The argument
uses the order of products fixed by the two columns. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Generation AreaLaw
open NativeIncidenceDiagram (Area)
open NativeIncidencePlane (Origin Grid Radial Plus Difference)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x y z u v n : X}
variable {A : X → X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem area_difference_iff (x y z : X) :
    AreaDifference Q e f x y z ↔ Difference Q e f x y z := by
  constructor
  · rintro ⟨_,_,g,h,test⟩
    exact (area_by_columns p g h (p.unit_right g.1) (p.unit_right g.2.1) _).mp test
  · intro sub
    have g := (p.incidence.projective_plus p.moves _ _ _).mpr sub
    obtain ⟨_,gu⟩ := p.incidence.make p.moves sub.1 g.1
    obtain ⟨_,gv⟩ := p.incidence.make p.moves (a:=e) (b:=e) (.inl rfl) (.inl rfl)
    exact ⟨_,_,gu,gv,(area_by_columns p gu gv (p.unit_right sub.1) (p.unit_right g.1) _).mpr sub⟩

theorem area_sum_columns (a : Anchor Q e) (gu : Grid Q e f x y u) (gv : Grid Q e f n e v)
    (hit : Q n e) (z : X) : Area Q e f u v z ↔ Plus Q e f x y z := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,ho,neg⟩ := (anchor_edge p.incidence p.moves a gv.1).mp (p.symmetric hit)
  obtain rfl := p.pin ho
  obtain ⟨_,yn⟩ := p.product gu.2.1 gv.1
  have opp := ops.commute p.origin
    (p.left_dist neg (p.unit_right gu.2.1) yn (p.times_zero_right gu.2.1))
  apply (area_by_columns p gu gv (p.unit_right gu.1) yn z).trans
  constructor
  · intro sub
    have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr sub).2.1
    exact p.plus_medial sub (ops.plus_zero gu.2.1 p.origin) opp (ops.plus_zero rz p.origin)
      (ops.commute p.origin (ops.plus_zero rz p.origin))
  · intro sum
    exact p.plus_medial (ops.commute p.origin (ops.plus_zero (product_axis yn) p.origin)) sum
      (ops.commute p.origin (ops.plus_zero gu.1 p.origin)) opp (ops.plus_zero gu.1 p.origin)

theorem area_sum_iff (a : Anchor Q e) (x y z : X) :
    AreaSum Q e f x y z ↔ Plus Q e f x y z := by
  constructor
  · rintro ⟨_,_,_,hit,gu,gv,ar⟩
    exact (area_sum_columns p a gu gv hit z).mp ar
  · intro sum
    obtain ⟨_,_,_,rn,_,hit⟩ := id a
    have g := (p.incidence.projective_plus p.moves _ _ _).mpr sum
    obtain ⟨_,gu⟩ := p.incidence.make p.moves g.1 g.2.1
    obtain ⟨_,gv⟩ := p.incidence.make p.moves (b:=e) rn (.inl rfl)
    exact ⟨_,_,_,hit,gu,gv,(area_sum_columns p a gu gv hit z).mpr sum⟩

theorem area_plus (a : Anchor Q e) (x y z : X) : Projective.plus Q e x y z ↔ AreaSum Q e f x y z :=
  (p.incidence.projective_plus p.moves x y z).trans (area_sum_iff p a x y z).symm

theorem area_times (x y z : X) : Projective.times Q e x y z ↔ AreaProduct Q e f x y z :=
  (p.incidence.projective_times p.moves x y z).trans (area_product_iff p x y z).symm

theorem area_minus (x y z : X) : Projective.minus Q e x y z ↔ AreaDifference Q e f x y z :=
  (p.incidence.projective_plus p.moves y z x).trans (area_difference_iff p x y z).symm

theorem area_power_iff (a : Anchor Q e) (x y z : X) :
    AreaPower Q e f x y z ↔ Projective.exponent Q e x y z := by
  constructor
  · exact fun v => ⟨v.1,fun R start step => v.2 R start fun j k b c prev inc mul =>
      step j k b c prev ((area_plus p a j e k).mpr inc) ((area_times p b x c).mpr mul)⟩
  · exact fun v => ⟨v.1,fun R start step => v.2 R start fun j k b c prev inc mul =>
      step j k b c prev ((area_plus p a j e k).mp inc) ((area_times p b x c).mp mul)⟩

theorem direct_area_arithmetic (a : Anchor Q e) (r : Flow.Arithmetic Q e A) : AreaArithmetic Q e f A := by
  have bits (x : X) : Projective.bit Q e x ↔ AreaBit Q e f x := area_times p x x x
  exact ⟨fun x y z => (r.plus x y z).trans (area_plus p a x y z),
    fun x y z => (r.minus x y z).trans (area_minus p x y z),
    fun x y z => (r.times x y z).trans (area_times p x y z),
    fun x y z => (r.powers x y z).trans (area_power_iff p a x y z).symm,
    fun x y z => (r.both x y z).trans (and_congr (bits x) (and_congr (bits y) (area_times p x y z))),
    fun x y z => (r.either x y z).trans (and_congr (bits x) (and_congr (bits y)
      (exists_congr fun u => exists_congr fun v => and_congr (area_plus p a x y u)
        (and_congr (area_times p x y v) (area_minus p u v z))))),
    fun x y => (r.inverse x y).trans (area_times p x y e)⟩

#print axioms area_difference_iff
#print axioms area_sum_columns
#print axioms area_sum_iff
#print axioms area_plus
#print axioms area_times
#print axioms area_minus
#print axioms area_power_iff
#print axioms direct_area_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
