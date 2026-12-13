import NativePolarTransportClosure

/-! Attach the local implications to every supported level. Recover the stronger table tests when the incidence admits a sweep. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Generation Continuity AreaLaw OrbitPlane OrbitPlane.Polar

structure PolarTransportReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : PencilOrbitReport Q e f i
  normalized : Sweep Q e → ∀ o, Origin Q o → Normalized Q e f o
  tests : Sweep Q e → ∀ K, Tests Q e f K ↔ Agree K (Dual Q e true)
  uniform : Sweep Q e → ∀ K, Tests Q e f K ↔ UniformArea Q e f K
  closure : Sweep Q e → ∀ K L o, Origin Q o →
    Agree K (Dual Q e true) → Agree L (Dual Q e false) → Polar.Closure K L e f o
  measured : Sweep Q e → ∀ A o, Origin Q o → Flow.Channel Q e A →
    Polar.Closure (Flow.Signed A true) (Flow.Signed A false) e f o
  returnTest : ∀ K o, Datum K e f o ↔
    ∃ L, Polar.Closure K L e f o ∧ ∀ B, Polar.Closure K B e f o → Agree B L

theorem polarTransport_report (h : Three Q e f i) : PolarTransportReport Q e f i := by
  have r := pencilOrbit_report h
  refine ⟨r,?_,?_,?_,?_,?_,fun _ _ => Polar.bootstrap⟩
  · intro s o ho
    have d := r.geometry s o ho
    exact Polar.normalized d.spine d.plane.anchor
  · intro s K
    obtain ⟨o,ho⟩ := (r.prior.prior.prior.plane.mp s).frame.origin
    have d := r.geometry s o ho
    exact (tests_iff d.spine d.plane.anchor).trans
      ⟨And.right,fun k => ⟨abelian_of_planar d.plane,k⟩⟩
  · intro s K
    obtain ⟨o,ho⟩ := (r.prior.prior.prior.plane.mp s).frame.origin
    have d := r.geometry s o ho
    exact tests_uniform d.spine d.plane.anchor
  · intro s K L o ho k l
    have d := r.geometry s o ho
    exact (regenerate d.spine d.plane.anchor (abelian_of_planar d.plane) k l).closure
  · intro s A o ho ch
    have d := r.geometry s o ho
    have a := d.plane.anchor
    have c : Abelian Q e f := abelian_of_planar d.plane
    have t := (decode d.spine a c ch).1
    exact (regenerate d.spine a c (t.signed true) (t.signed false)).closure

#print axioms PolarTransportReport
#print axioms polarTransport_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
