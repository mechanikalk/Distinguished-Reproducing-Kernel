import NativePencilOrbitState

/-! The properties that are read back at each supported level. Only the motion-dependent results require a sweep. -/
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

open Generation Continuity AreaLaw OrbitPlane

structure PencilOrbitReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : AreaReport Q e f i
  geometry : Sweep Q e → ∀ o, Origin Q o → Drawing Q e f o
  recover : Sweep Q e → ∀ o, Origin Q o → OrbitPlane.Recovered Q e f o
  motions : Sweep Q e → ∀ K L, Agree K (Dual Q e true) → Agree L (Dual Q e false) →
    JointFull Q e K L ∧ (∀ S, TableAction K S ↔ TableAction L S)
  back : Sweep Q e → ∀ K b, Survey Q e f K b →
    ClosedDrawing K ∧ OneSide K ∧ ¬ OneSide (Transposed K)

theorem pencilOrbit_report (h : Three Q e f i) : PencilOrbitReport Q e f i := by
  have r := area_report h
  have plane (s : Sweep Q e) := r.prior.prior.plane.mp s
  have draw (s : Sweep Q e) {o} (ho : Origin Q o) := drawing_iff.mpr ⟨plane s,ho⟩
  refine ⟨r,fun s _ ho => draw s ho,fun s _ ho => (draw s ho).recover,?_,?_⟩
  · intro s K L a b
    obtain ⟨_,ho⟩ := (plane s).frame.origin
    have m := (planar_iff.mp (plane s)).mobile ho
    exact ⟨(joint_full_iff m.panel true a false b).mpr (mobile_iff.mp m).2,
      fun _ => (action_iff m.panel m.bootstrap.clean true a).trans
        (action_iff m.panel m.bootstrap.clean false b).symm⟩
  · intro s K b test
    obtain ⟨_,v,n⟩ := r.replay s K b test
    exact ⟨closed_iff.mpr v,one_side_iff.mpr (reproducing_iff.mp (realized_table.mp v)).state,
      fun t => n (one_side_iff.mp t)⟩

#print axioms PencilOrbitReport
#print axioms pencilOrbit_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
