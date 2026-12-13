import NativePolarTransportLiftAreaCore

/-! Lift the area calculations, including the chart domain, each finite
secant measurement, and the fallback rule on an empty chart. -/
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

omit l in
theorem sample_fields {R : Y → Y → Prop} :
    AreaLaw.Sample R a b x y w v h u s r j ↔
    NativeIncidenceDiagram.Shift R a b x y h ∧ ¬ Origin R h ∧ Scale R a b h u x ∧ ¬ Origin R s ∧
      ∃ t d m n c, ¬ Origin R t ∧ Scale R a b t v d ∧ AddPoint R a b x d m ∧
        NativeIncidenceDiagram.Shift R a b m y s ∧ Scale R a b s n m ∧
        AddPoint R a b u r n ∧ Scale R a b h w c ∧ Scale R a b t c j :=
  ⟨fun g => ⟨g.base,g.here,g.ax,g.there,g.chord⟩,
    fun g => ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2⟩⟩

variable (p : Spine Q e f o) (ea : π a=e) (fb : π b=f)
include p ea fb

theorem area_product : AreaProduct (Pull Q π) a b x y z ↔ AreaProduct Q e f (π x) (π y) (π z) :=
  l.witness fun _ => l.witness fun _ => l.witness fun _ =>
    and_congr (l.origin _) (and_congr (l.grid p ea fb)
      (and_congr (l.grid p ea fb) (l.area p ea fb)))

theorem area_sum : AreaSum (Pull Q π) a b x y z ↔ AreaSum Q e f (π x) (π y) (π z) := by
  subst e
  exact l.witness fun _ => l.witness fun _ => l.witness fun _ =>
    and_congr Iff.rfl (and_congr (l.grid p rfl fb)
      (and_congr (l.grid p rfl fb) (l.area p rfl fb)))

theorem area_difference : AreaDifference (Pull Q π) a b x y z ↔
    AreaDifference Q e f (π x) (π y) (π z) := by
  subst e
  exact l.witness fun _ => l.witness fun _ =>
    and_congr (l.grid p rfl fb) (and_congr (l.grid p rfl fb) (l.area p rfl fb))

theorem volume : Volume (Pull Q π) a b x y z ↔ Volume Q e f (π x) (π y) (π z) := by
  subst e f
  exact l.witness fun _ => and_congr (l.stretch_on p rfl rfl) (l.witness fun _ =>
    and_congr (l.stretch_on p rfl rfl) (l.area p rfl rfl))

theorem signed_volume (sign : Bool) :
    SignedVolume (Pull Q π) a b sign x y z ↔ SignedVolume Q e f sign (π x) (π y) (π z) := by
  cases sign
  · exact l.witness fun _ => and_congr (l.origin _) (l.witness fun _ =>
      and_congr (l.add_point p ea fb) (l.witness fun _ =>
        and_congr (l.volume p ea fb) (l.reciprocal p ea fb)))
  · exact l.volume p ea fb

theorem chart_at : ChartAt (Pull Q π) a b x y z ↔ ChartAt Q e f (π x) (π y) (π z) :=
  l.witness fun _ => and_congr (l.shift p ea fb)
    (and_congr (not_congr (l.origin _)) (l.scale p ea fb))

theorem sample : AreaLaw.Sample (Pull Q π) a b x y w v h u s r j ↔
    AreaLaw.Sample Q e f (π x) (π y) (π w) (π v) (π h) (π u) (π s) (π r) (π j) := by
  refine sample_fields.trans (Iff.trans ?_ sample_fields.symm)
  refine and_congr (l.shift p ea fb) (and_congr (not_congr (l.origin _))
    (and_congr (l.scale p ea fb) (and_congr (not_congr (l.origin _)) ?_)))
  refine l.witness fun _ => l.witness fun _ => l.witness fun _ =>
    l.witness fun _ => l.witness fun _ => ?_
  exact and_congr (not_congr (l.origin _)) (and_congr (l.scale p ea fb)
    (and_congr (l.add_point p ea fb) (and_congr (l.shift p ea fb)
    (and_congr (l.scale p ea fb) (and_congr (l.add_point p ea fb)
    (and_congr (l.scale p ea fb) (l.scale p ea fb)))))))

theorem secant : Secant (Pull Q π) a b x y w v ↔ Secant Q e f (π x) (π y) (π w) (π v) :=
  l.witness fun _ => l.witness fun _ => l.witness fun _ =>
    l.witness fun _ => l.witness fun _ => and_congr (l.sample p ea fb) (l.scale p ea fb)

theorem measured : Measured (Pull Q π) a b x y z ↔ Measured Q e f (π x) (π y) (π z) := by
  refine l.witness fun _ => l.witness fun _ => l.witness fun _ =>
    l.witness fun _ => l.witness fun _ => l.witness fun _ => ?_
  exact and_congr (l.area p ea fb) (and_congr (not_congr (l.origin _))
    (and_congr (l.secant p ea fb) (and_congr (l.secant p ea fb)
    (and_congr (l.area p ea fb) (l.times p ea fb)))))

theorem ratio : Ratio (Pull Q π) a b x y z ↔ Ratio Q e f (π x) (π y) (π z) :=
  or_congr (l.measured p ea fb)
    (and_congr (not_congr (l.witness fun _ => l.chart_at p ea fb)) (l.origin _))

theorem signed_ratio (sign : Bool) :
    SignedRatio (Pull Q π) a b sign x y z ↔ SignedRatio Q e f sign (π x) (π y) (π z) := by
  cases sign
  · exact l.witness fun _ => and_congr (l.origin _) (l.witness fun _ =>
      and_congr (l.add_point p ea fb) (l.witness fun _ =>
        and_congr (l.ratio p ea fb) (l.reciprocal p ea fb)))
  · exact l.ratio p ea fb

#print axioms sample_fields
#print axioms area_product
#print axioms area_sum
#print axioms area_difference
#print axioms volume
#print axioms signed_volume
#print axioms chart_at
#print axioms sample
#print axioms secant
#print axioms measured
#print axioms ratio
#print axioms signed_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift
