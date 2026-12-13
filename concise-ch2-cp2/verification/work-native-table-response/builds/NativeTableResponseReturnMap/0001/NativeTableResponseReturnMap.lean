import NativeTableResponseRecovery

/-! Exact reproduction in a single cell implies reproduction in every cell. The output satisfies the entire input law, and both readings are unchanged. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem MotionData.projection (d : MotionData K e f o) (v : Agree L (Dual (KernelEdges K) e true)) :
    PencilData L e f o ∧ Equivalent (KernelEdges K) (KernelEdges L) ∧
    Agree (ReadQ K) (ReadQ L) ∧ Agree (ReadS K) (ReadS L) := by
  obtain ⟨q,s⟩ := read_both d.spine d.anchor d.comm true v
  exact ⟨pencil_data_iff.mpr (regenerate d.spine d.anchor d.comm v
    (L:=Dual (KernelEdges K) e false) (fun _ _ _ => Iff.rfl)).1,
    fun x y => (dual_edges d.spine d.anchor d.comm x y).trans (v.edges x y).symm,
    fun x y z => (d.readings.1 x y z).trans (q x y z).symm,
    fun x y z => (d.readings.2 x y z).trans (s x y z).symm⟩

theorem MotionData.fixed (d : MotionData K e f o)
    (v : Agree L (Dual (KernelEdges K) e true)) :
    PencilData K e f o ↔ Agree K L :=
  ⟨fun k x y z => (k.agree x y z).trans (v x y z).symm,
    fun h => pencil_data_iff.mpr (datum_iff.mpr ⟨d.spine,d.anchor,d.comm,
      fun x y z => (h x y z).trans (v x y z)⟩)⟩

theorem MotionData.diagonal (d : MotionData K e f o)
    (v : Agree L (Dual (KernelEdges K) e true)) :
    PencilData K e f o ↔ ∀ z, K e e z ↔ L e e z :=
  (d.fixed v).trans (d.rigid (d.projection v).1.motion (d.projection v).2.1)

theorem quadrance_iff : Datum K e f o ↔ MotionData K e f o ∧ Agree K (FromQuadrance K) := by
  apply pencil_data_iff.symm.trans
  exact ⟨fun d => ⟨d.motion,(d.motion.fixed d.motion.quadrance).mp d⟩,
    fun ⟨h,q⟩ => (h.fixed h.quadrance).mpr q⟩

theorem spread_iff : Datum K e f o ↔ MotionData K e f o ∧ Agree K (FromSpread K) := by
  apply pencil_data_iff.symm.trans
  exact ⟨fun d => ⟨d.motion,(d.motion.fixed d.motion.spread).mp d⟩,
    fun ⟨h,q⟩ => (h.fixed h.spread).mpr q⟩

theorem MotionData.repeat (d : MotionData K e f o)
    (v : Agree L (Dual (KernelEdges K) e true)) :
    MotionData L e f o ∧ Agree L (FromQuadrance L) ∧ Agree L (FromSpread L) := by
  have r := pencil_data_iff.mp (d.projection v).1
  exact ⟨(quadrance_iff.mp r).1,(quadrance_iff.mp r).2,(spread_iff.mp r).2⟩

#print axioms MotionData.projection
#print axioms MotionData.fixed
#print axioms MotionData.diagonal
#print axioms quadrance_iff
#print axioms spread_iff
#print axioms MotionData.repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
