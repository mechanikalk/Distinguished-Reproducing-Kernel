import NativePolarTransportMirror
import NativePolarTransportLabels
import NativePolarTransportLiftMetric

/-! Survey tests descend along the flag projection. The equality used in
the sampling test compares a radial label, so uniqueness on that fibre
suffices. No choice of a mirror on the original carrier is required. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation AreaLaw
open NativeIncidencePlane (Origin Radial)
variable {X Y : Type} {Q : X → X → Prop} {π : Y → X} {e f o : X}
variable {a b c x y z : Y} {K : X → X → X → Prop}

namespace Lift
variable (l : Lift Q e π) (p : Spine Q e f o) (ea : π a=e) (fb : π b=f)
include l p ea fb

theorem finite_ratio (s : Bool) : FiniteRatio (Pull Q π) a b s x y z ↔
    FiniteRatio Q e f s (π x) (π y) (π z) := by
  cases s
  · subst e
    exact l.witness fun _ => and_congr (l.origin _) (l.witness fun _ =>
      and_congr (l.add_point p rfl fb) (l.witness fun _ =>
        and_congr (l.measured p rfl fb) (l.times p rfl fb)))
  · exact l.measured p ea fb

variable (oc : π c=o) (h : Anchor Q e) (s : Bool)
include oc h s

theorem reflects : Reflects (Pull Q π) a b (Table K π) s ↔ Reflects Q e f K s := by
  refine l.every fun _ => l.every fun _ => l.every fun _ => l.every fun _ =>
    l.every fun _ => l.every fun _ => l.every fun _ => l.every fun _ => ?_
  exact imp_congr (l.form p ea fb oc h s) (imp_congr (l.form p ea fb oc h s)
    (imp_congr (l.opposite p ea fb) (imp_congr Iff.rfl (imp_congr Iff.rfl (l.opposite p ea fb)))))

omit l p ea fb oc h s in
theorem radial_guard {A B C D : Prop} (eq : A ↔ B) (test : B → (C ↔ D)) :
    (A → C) ↔ (B → D) :=
  ⟨fun g b => (test b).mp (g (eq.mpr b)),fun g a => (test (eq.mp a)).mpr (g (eq.mp a))⟩

theorem samples : AreaLaw.Samples (Pull Q π) a b (Table K π) s ↔ AreaLaw.Samples Q e f K s := by
  refine l.every fun u => radial_guard (l.axis_iff ea u) fun ru =>
    imp_congr (not_congr (l.origin u)) ?_
  refine l.witness fun _ => l.witness fun _ => l.witness fun t => l.witness fun _ => ?_
  have eq : u=t ↔ π u=π t := ⟨congrArg π,l.single ru⟩
  exact and_congr (l.form p ea fb oc h s) (and_congr (or_congr eq (l.opposite p ea fb))
    (and_congr Iff.rfl (l.finite_ratio p ea fb s)))

theorem survey : Survey (Pull Q π) a b (Table K π) s ↔ Survey Q e f K s :=
  and_congr (l.every fun _ => l.every fun _ => l.witness fun _ => Iff.rfl)
    (and_congr (l.reflects p ea fb oc h s) (l.samples p ea fb oc h s))

theorem dual_agree : Agree (Table K π) (Dual (Pull Q π) a s) ↔ Agree K (Dual Q e s) :=
  l.every fun _ => l.every fun _ => l.every fun _ => equivalence (l.dual p ea fb oc h s)

#print axioms finite_ratio
#print axioms reflects
#print axioms radial_guard
#print axioms samples
#print axioms survey
#print axioms dual_agree
end Lift

theorem survey_iff_direct (p : Spine Q e f o) (a : Anchor Q e) (b : Abelian Q e f) (s : Bool) :
    Survey Q e f K s ↔ Agree K (Dual Q e s) := by
  have l := flag_lift p
  have d := flag_drawing p a b
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  exact (l.survey p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a s).symm.trans
    ((AreaLaw.survey_iff m.panel (m.bootstrap.clean _) s).trans
      (l.dual_agree p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a s))

#print axioms survey_iff_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
