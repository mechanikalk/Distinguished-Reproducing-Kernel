import NativePolarTransportLiftArea
import NativePolarTransportMetric

/-! The two signed metric graphs, Gram-area graphs and ordered cubic tables
are stable under pulling back points. These are equivalences of relations,
including on the part of a chart where no reading exists. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift
open Generation AreaLaw Seed
variable {X Y : Type} {Q : X → X → Prop} {π : Y → X} {e f o : X}
variable {a b c x y z q t : Y}
variable (l : Lift Q e π) (p : Spine Q e f o) (ea : π a=e) (fb : π b=f) (oc : π c=o)
include l p ea fb oc

theorem anchor (h : Anchor Q e) : Anchor (Pull Q π) a :=
  (l.spine p ea fb oc).step_iff.mp (l.step p ea fb oc (p.step_iff.mpr h))

theorem projective_pair (h : Anchor Q e) :
    Projective.pairing (Pull Q π) a x y z ↔ Projective.pairing Q e (π x) (π y) (π z) :=
  (projective_pair_iff (l.spine p ea fb oc) (l.anchor p ea fb oc h)).trans
    ((l.pairing_on p ea fb).trans (projective_pair_iff p h).symm)

theorem projective_star :
    Projective.star (Pull Q π) a x y ↔ Projective.star Q e (π x) (π y) :=
  (projective_star_iff (l.spine p ea fb oc)).trans
    ((l.conjugate p ea fb).trans (projective_star_iff p).symm)

theorem projective_times :
    Projective.times (Pull Q π) a x y z ↔ Projective.times Q e (π x) (π y) (π z) := by
  have r := l.spine p ea fb oc
  exact (r.incidence.projective_times r.moves _ _ _).trans
    ((l.times p ea fb).trans (p.incidence.projective_times p.moves _ _ _).symm)

theorem projective_plus :
    Projective.plus (Pull Q π) a x y z ↔ Projective.plus Q e (π x) (π y) (π z) := by
  have r := l.spine p ea fb oc
  exact (r.incidence.projective_plus r.moves _ _ _).trans
    ((l.plus p ea fb).trans (p.incidence.projective_plus p.moves _ _ _).symm)

theorem inverse :
    Projective.inverse (Pull Q π) a x y ↔ Projective.inverse Q e (π x) (π y) := by
  subst e
  exact l.projective_times p rfl fb oc

theorem cube : Cube (Pull Q π) a x y ↔ Cube Q e (π x) (π y) :=
  l.witness fun _ => and_congr (l.projective_times p ea fb oc) (l.projective_times p ea fb oc)

variable (h : Anchor Q e) (s : Bool)
include h s

theorem form : Projective.form (Pull Q π) a s x y z ↔ Projective.form Q e s (π x) (π y) (π z) := by
  subst e
  refine l.witness fun _ => and_congr (l.projective_pair p rfl fb oc h) ?_
  cases s <;> exact l.projective_plus p rfl fb oc

theorem denom : Projective.denom (Pull Q π) a s x y z ↔ Projective.denom Q e s (π x) (π y) (π z) :=
  l.witness fun _ => and_congr (l.form p ea fb oc h s)
    (l.witness fun _ => and_congr (l.form p ea fb oc h s) (l.projective_times p ea fb oc))

theorem domain : Projective.domain (Pull Q π) a s x y ↔ Projective.domain Q e s (π x) (π y) :=
  l.witness fun _ => and_congr (l.denom p ea fb oc h s) (not_congr (l.origin _))

theorem metric : Projective.metric (Pull Q π) a s x y q t ↔
    Projective.metric Q e s (π x) (π y) (π q) (π t) := by
  subst e
  refine l.witness fun _ => and_congr (l.denom p rfl fb oc h s) (l.witness fun _ =>
    and_congr (l.inverse p rfl fb oc) (l.witness fun _ =>
    and_congr (l.form p rfl fb oc h s) (l.witness fun _ =>
    and_congr (l.projective_star p rfl fb oc) (l.witness fun _ => ?_))))
  exact and_congr (l.projective_times p rfl fb oc)
    (and_congr (l.projective_times p rfl fb oc) (l.projective_plus p rfl fb oc))

theorem quadrance : Projective.quadrance (Pull Q π) a s x y q ↔
    Projective.quadrance Q e s (π x) (π y) (π q) :=
  l.witness fun _ => l.metric p ea fb oc h s

theorem spread : Projective.spread (Pull Q π) a s x y t ↔
    Projective.spread Q e s (π x) (π y) (π t) :=
  l.witness fun _ => l.metric p ea fb oc h s

theorem gram : GramAreas (Pull Q π) a b s x y q t ↔
    GramAreas Q e f s (π x) (π y) (π q) (π t) := by
  refine l.witness fun _ => l.witness fun _ => l.witness fun _ =>
    l.witness fun _ => l.witness fun _ => l.witness fun _ =>
    l.witness fun _ => l.witness fun _ => l.witness fun _ => ?_
  refine and_congr (l.form p ea fb oc h s) (and_congr (l.form p ea fb oc h s)
    (and_congr (l.form p ea fb oc h s) (and_congr (l.form p ea fb oc h s) ?_)))
  refine and_congr (l.grid p ea fb) (and_congr (l.grid p ea fb)
    (and_congr (l.area_product p ea fb) (and_congr (not_congr (l.origin _)) ?_)))
  exact and_congr (l.area_product p ea fb) (and_congr (l.area p ea fb)
    (and_congr (l.area_product p ea fb) (l.area_product p ea fb)))

theorem dual : Dual (Pull Q π) a s x y z ↔ Dual Q e s (π x) (π y) (π z) := by
  refine l.witness fun _ => and_congr (l.form p ea fb oc h s) ?_
  cases s
  · exact l.witness fun _ => and_congr (l.cube p ea fb oc)
      (or_congr (and_congr (l.origin _) (l.origin _)) (l.inverse p ea fb oc))
  · exact l.cube p ea fb oc

#print axioms anchor
#print axioms projective_pair
#print axioms projective_star
#print axioms projective_times
#print axioms projective_plus
#print axioms inverse
#print axioms cube
#print axioms form
#print axioms denom
#print axioms domain
#print axioms metric
#print axioms quadrance
#print axioms spread
#print axioms gram
#print axioms dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift
