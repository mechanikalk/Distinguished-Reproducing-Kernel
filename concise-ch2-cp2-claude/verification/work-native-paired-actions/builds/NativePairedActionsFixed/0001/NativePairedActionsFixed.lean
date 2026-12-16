import NativePairedActionsGround
import NativePairedActionsVisible
import NativePairedActionsRecover

/-! A fixed point is tested by paired index changes and one intrinsic rereading. Neither a path law nor any predeclared time, area or metric occurs in the test. -/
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

theorem Sound.dual (d : Sound K e f o) :
    Agree (Reread K) (Dual (KernelEdges K) e true) :=
  fun x y z => (d.reread x y z).trans (scan_dual d.spine x y z)

theorem datum_sound (d : Datum K e f o) : Sound K e f o := by
  have p := pencil_data_iff.mpr d
  refine ⟨⟨datum_frame d,o,p.constant.mpr ⟨p.spine.origin,rfl⟩⟩,?_⟩
  intro x y z k v u row
  obtain rfl := (p.constant.mp row).2
  exact (scan_dual p.spine x y z).mpr ((p.agree x y z).mp k)

theorem datum_fixed (d : Datum K e f o) : Agree K (Reread K) :=
  fun x y z => ((pencil_data_iff.mpr d).agree x y z).trans ((datum_sound d).dual x y z).symm

theorem fixed_iff : Datum K e f o ↔ Marked K e f o ∧ Agree K (Reread K) := by
  refine ⟨fun h => ⟨(datum_sound h).1,datum_fixed h⟩,?_⟩
  rintro ⟨m,g⟩
  have d : Sound K e f o := ⟨m,fun x y z => (g x y z).mp⟩
  have k : Agree K (Dual (KernelEdges K) e true) := fun x y z =>
    (g x y z).trans (d.dual x y z)
  exact datum_iff.mpr ⟨d.spine,d.anchor,paired_comm d.spine d.anchor m.1.reach k,k⟩

theorem Sound.fixed (d : Sound K e f o) :
    Agree K (Reread K) ↔ ∀ x y, ∃ z, K x y z := by
  constructor
  · intro j x y
    obtain ⟨_,_,g,_⟩ := scan_total d.spine x y
    exact ⟨_,(j _ _ _).mpr ((d.reread _ _ _).mpr g)⟩
  · intro t x y z
    refine ⟨d.2 x y z,fun v => ?_⟩
    obtain ⟨w,k⟩ := t x y
    obtain ⟨_,_,_,one⟩ := scan_total d.spine x y
    exact ((one _ (d.value _ _ _ k)).trans (one _ ((d.reread _ _ _).mp v)).symm) ▸ k

theorem visible_of_total (g : ∀ x y, ∃ z, K x y z) : Visible K e := by
  intro a _
  obtain ⟨_,k⟩ := g a e
  exact ⟨a,e,_,fun _ _ => Iff.rfl,k⟩

theorem motion_of_fixed (m : Marked K e f o) (g : Agree K (Reread K)) :
    MotionData K e f o :=
  (pencil_data_iff.mpr (fixed_iff.mpr ⟨m,g⟩)).motion

#print axioms Sound.dual
#print axioms datum_sound
#print axioms datum_fixed
#print axioms fixed_iff
#print axioms Sound.fixed
#print axioms visible_of_total
#print axioms motion_of_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
