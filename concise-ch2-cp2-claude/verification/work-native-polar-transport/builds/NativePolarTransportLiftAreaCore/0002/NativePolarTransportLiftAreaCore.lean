import NativePolarTransportLiftGrid
import NativePolarTransportConjugate

/-! Surjectivity transports witnesses in both directions. This also works
for the universal test defining conjugation, independently of whether it
has already been identified with the adjoint. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift
open Generation AreaLaw
open NativeIncidencePlane (Origin Radial Opposite Difference Conjugate Pairing AddPoint Reciprocal)
open NativeIncidenceDiagram (Scale Area Stretch Volume SignedVolume)
variable {X Y : Type} {Q : X → X → Prop} {π : Y → X} {e f o : X}
variable {a b x y z u v w k h r s t j : Y}
variable (l : Lift Q e π)
include l

theorem witness {U : Y → Prop} {V : X → Prop} (h : ∀ y, U y ↔ V (π y)) :
    (∃ y, U y) ↔ ∃ x, V x := by
  constructor
  · rintro ⟨y,g⟩
    exact ⟨_,(h y).mp g⟩
  · rintro ⟨x,g⟩
    obtain ⟨y,rfl⟩ := l.onto x
    exact ⟨y,(h y).mpr g⟩

theorem every {U : Y → Prop} {V : X → Prop} (h : ∀ y, U y ↔ V (π y)) :
    (∀ y, U y) ↔ ∀ x, V x := by
  constructor
  · intro g x
    obtain ⟨y,rfl⟩ := l.onto x
    exact (h y).mp (g y)
  · exact fun g y => (h y).mpr (g (π y))

theorem axis_iff (ea : π a=e) (x : Y) : Radial (Pull Q π) a x ↔ Radial Q e (π x) := by
  subst e
  exact l.radial_iff (.inl rfl) x

variable (p : Spine Q e f o) (ea : π a=e) (fb : π b=f)
include p ea fb

theorem opposite : Opposite (Pull Q π) a b x y ↔ Opposite Q e f (π x) (π y) :=
  l.witness fun _ => and_congr (l.origin _) (l.plus p ea fb)

theorem reciprocal : Reciprocal (Pull Q π) a b x y ↔ Reciprocal Q e f (π x) (π y) := by
  subst e
  exact or_congr (and_congr (l.origin _) (l.origin _)) (l.times p rfl fb)

omit l p ea fb in
theorem equivalence {A B C : Prop} (t : B ↔ C) : (A ↔ B) ↔ (A ↔ C) :=
  ⟨fun q => q.trans t,fun q => q.trans t.symm⟩

theorem conjugate : Conjugate (Pull Q π) a b x y ↔ Conjugate Q e f (π x) (π y) := by
  subst e
  refine and_congr (l.axis_iff rfl _) (and_congr (l.axis_iff rfl _) (l.every fun _ => ?_))
  exact imp_congr (l.axis_iff rfl _) (equivalence (l.witness fun _ =>
    and_congr (l.times p rfl fb) (l.opposite p rfl fb)))

theorem pairing_on : Pairing (Pull Q π) a b x y z ↔ Pairing Q e f (π x) (π y) (π z) := by
  refine l.witness fun _ => l.witness fun _ => l.witness fun _ => l.witness fun _ =>
    l.witness fun _ => l.witness fun _ => l.witness fun _ => l.witness fun _ => ?_
  exact and_congr (l.grid p ea fb) (and_congr (l.grid p ea fb)
    (and_congr (l.conjugate p ea fb) (and_congr (l.conjugate p ea fb)
    (and_congr (l.times p ea fb) (and_congr (l.times p ea fb) (l.plus p ea fb))))))

theorem pairing (_anc : Anchor Q e) :
    Pairing (Pull Q π) a b x y z ↔ Pairing Q e f (π x) (π y) (π z) :=
  l.pairing_on p ea fb

theorem scale : Scale (Pull Q π) a b x y z ↔ Scale Q e f (π x) (π y) (π z) := by
  refine and_congr (l.axis_iff ea _) (l.witness fun _ => l.witness fun _ =>
    l.witness fun _ => l.witness fun _ => ?_)
  exact and_congr (l.grid p ea fb) (and_congr (l.times p ea fb)
    (and_congr (l.times p ea fb) (l.grid p ea fb)))

theorem add_point : AddPoint (Pull Q π) a b x y z ↔ AddPoint Q e f (π x) (π y) (π z) := by
  refine l.witness fun _ => l.witness fun _ => l.witness fun _ =>
    l.witness fun _ => l.witness fun _ => l.witness fun _ => ?_
  exact and_congr (l.grid p ea fb) (and_congr (l.grid p ea fb)
    (and_congr (l.plus p ea fb) (and_congr (l.plus p ea fb) (l.grid p ea fb))))

theorem area : Area (Pull Q π) a b x y z ↔ Area Q e f (π x) (π y) (π z) := by
  refine l.witness fun _ => l.witness fun _ => l.witness fun _ =>
    l.witness fun _ => l.witness fun _ => l.witness fun _ => ?_
  exact and_congr (l.grid p ea fb) (and_congr (l.grid p ea fb)
    (and_congr (l.times p ea fb) (and_congr (l.times p ea fb) (l.plus p ea fb))))

theorem shift : NativeIncidenceDiagram.Shift (Pull Q π) a b x y z ↔
    NativeIncidenceDiagram.Shift Q e f (π x) (π y) (π z) := by
  subst e
  exact l.witness fun _ => and_congr (l.pairing_on p rfl fb) (l.plus p rfl fb)

theorem stretch_on : Stretch (Pull Q π) a b x y w z ↔ Stretch Q e f (π x) (π y) (π w) (π z) :=
  l.witness fun _ => and_congr (l.pairing_on p ea fb) (l.witness fun _ =>
    and_congr (l.scale p ea fb) (l.witness fun _ => and_congr (l.add_point p ea fb)
    (l.witness fun _ => and_congr (l.shift p ea fb) (l.scale p ea fb))))

theorem stretch (_anc : Anchor Q e) :
    Stretch (Pull Q π) a b x y w z ↔ Stretch Q e f (π x) (π y) (π w) (π z) :=
  l.stretch_on p ea fb

#print axioms witness
#print axioms every
#print axioms axis_iff
#print axioms opposite
#print axioms reciprocal
#print axioms equivalence
#print axioms conjugate
#print axioms pairing_on
#print axioms pairing
#print axioms scale
#print axioms add_point
#print axioms area
#print axioms shift
#print axioms stretch_on
#print axioms stretch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift
