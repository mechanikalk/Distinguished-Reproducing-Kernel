import NativePairedActionsEquations
import NativePairedActionsSurvival
import NativePairedActionsIdentity

/-! The slide and action tests recover exactly the admissible full tables. A partial table can be completed without assuming commutativity. -/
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

theorem Input.sound (d : Input K e f o) : Sound K e f o := by
  have v : ∀ x y z, K x y z → Scan (KernelEdges K) e x y z :=
    fun x y z k => (d.1.reply x y z).mp (d.2 x y z k)
  obtain ⟨_,_,_,_,_,row⟩ := d.1.meeting
  exact ⟨⟨d.1,_,(constant_unit d.1 v row) ▸ row⟩, fun x y z k _ _ r =>
     (constant_unit d.1 v r).symm ▸ v x y z k⟩

theorem input_iff : Input K e f o ↔ Sound K e f o :=
  ⟨Input.sound, fun d => ⟨d.1.1,fun x y z k => (d.1.1.reply x y z).mpr (d.value x y z k)⟩⟩

theorem Input.reply (d : Input K e f o) : Agree (Reply K e f o) (Reread K) :=
  fun x y z => (d.1.reply x y z).trans (d.sound.reread x y z).symm

theorem Rebuilds.input (d : Rebuilds K e f o) : Input K e f o :=
  ⟨d.1,fun x y z => (d.2 x y z).mp⟩

theorem rebuilds_iff : Rebuilds K e f o ↔ Datum K e f o := by
  constructor
  · intro d
    exact fixed_iff.mpr ⟨d.input.sound.1,fun x y z =>
      (d.2 x y z).trans (d.input.reply x y z)⟩
  · intro d
    have h := input_iff.mpr (datum_sound d)
    exact ⟨h.1,fun x y z => (datum_fixed d x y z).trans (h.reply x y z).symm⟩

theorem Input.full (d : Input K e f o) :
    Rebuilds K e f o ↔ ∀ x y, ∃ z, K x y z :=
  ⟨fun h => d.sound.fixed.mp (datum_fixed (rebuilds_iff.mp h)), fun h =>
    rebuilds_iff.mpr (fixed_iff.mpr ⟨d.sound.1,d.sound.fixed.mpr h⟩)⟩

theorem Input.comm (d : Input K e f o) (v : Occupied K e o) : Abelian (KernelEdges K) e f :=
  d.sound.comm (d.1.occupied.mp v)

theorem Input.complete (d : Input K e f o) (v : Occupied K e o) :
    Rebuilds (Reread K) e f o :=
  rebuilds_iff.mpr (d.sound.complete (d.comm v))

theorem Input.rebuild (d : Input K e f o) (v : Occupied K e o) :
    Rebuilds (Reply K e f o) e f o :=
  rebuilds_iff.mpr (regenerate d.sound.spine d.sound.anchor (d.comm v)
    (fun x y z => (d.reply x y z).trans (d.sound.dual x y z))
    (L:=Dual (KernelEdges K) e false) (fun _ _ _ => Iff.rfl)).1

theorem Input.survive (d : Input K e f o) :
    Persists K o ↔ Rebuilds (Reread K) e f o :=
  d.sound.survival.2.2.symm.trans rebuilds_iff.symm

theorem Input.synchronized (d : Input K e f o) (v : Occupied K e o) :
    MotionData (Reread K) e f o :=
  (pencil_data_iff.mpr (rebuilds_iff.mp (d.complete v))).motion

theorem bootstrap : Rebuilds K e f o ↔ ∃ L, Polar.Closure K L e f o ∧
    ∀ B, Polar.Closure K B e f o → Agree B L :=
  rebuilds_iff.trans Polar.bootstrap

#print axioms Input.sound
#print axioms input_iff
#print axioms Input.reply
#print axioms Rebuilds.input
#print axioms rebuilds_iff
#print axioms Input.full
#print axioms Input.comm
#print axioms Input.complete
#print axioms Input.rebuild
#print axioms Input.survive
#print axioms Input.synchronized
#print axioms bootstrap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
