import NativePencilOrbitData

/-! Starting with a drawing, either reconstructed measurement regenerates the two tables. Conversely the compact table alone supplies its reciprocal partner. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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

theorem draw_pair (d : Drawing Q e f o) (a : Agree K (Dual Q e true))
    (b : Agree L (Dual Q e false)) : Paired K L e f o := by
  have p := d.plane
  have m := (planar_iff.mp p).mobile d.spine.origin
  have eq : Equivalent Q (KernelEdges K) :=
    fun x y => (m.panel.direct_edges x y).trans (a.edges x y).symm
  exact paired_iff.mpr ⟨(eq.origin o).mp d.spine.origin,planar_iff.mpr (m.transfer eq).plane,
    fun x y z => (a x y z).trans (eq.dual e true x y z),
    fun x y z => (b x y z).trans (eq.dual e false x y z)⟩

theorem Drawing.ratios (d : Drawing Q e f o) :
    Paired (SignedRatio Q e f true) (SignedRatio Q e f false) e f o := by
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  exact draw_pair d (signed_ratio m.panel (m.bootstrap.clean e) true)
    (signed_ratio m.panel (m.bootstrap.clean e) false)

theorem Drawing.decode (d : Drawing Q e f o) (a : Flow.Channel Q e A) :
    Paired (FromMetric A true) (FromMetric A false) e f o := by
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  exact draw_pair d (from_metric m a true) (from_metric m a false)

theorem CompactData.partner (k : CompactData K e f o) :
    Paired K (SignedRatio (KernelEdges K) e f false) e f o ∧
    ∀ L, Paired K L e f o → Agree L (SignedRatio (KernelEdges K) e f false) := by
  obtain ⟨ho,d,a⟩ := compact_iff.mp k
  have m := (planar_iff.mp d).mobile ho
  have g := signed_ratio m.panel (m.bootstrap.clean e) false
  exact ⟨paired_iff.mpr ⟨ho,d,a,g⟩,fun _ h x y z =>
    ((paired_iff.mp h).2.2.2 x y z).trans (g x y z).symm⟩

theorem Paired.symmetries (h : Paired K L e f o) :
    JointFull (KernelEdges K) e K L ∧
    (∀ S, TableAction K S ↔ TableAction L S) ∧
    (∀ S, TableAction L S ↔ PairAction (KernelEdges K) e f S) ∧
    TableOrbits K e f ∧ TableOrbits L e f := by
  obtain ⟨ho,d,a,b⟩ := paired_iff.mp h
  have m := (planar_iff.mp d).mobile ho
  exact ⟨(joint_full_iff m.panel true a false b).mpr (mobile_iff.mp m).2,
    fun _ => (action_iff m.panel m.bootstrap.clean true a).trans (action_iff m.panel m.bootstrap.clean false b).symm,fun _ => action_iff m.panel m.bootstrap.clean false b,
    table_orbits_of_dual m true a,table_orbits_of_dual m false b⟩

#print axioms draw_pair
#print axioms Drawing.ratios
#print axioms Drawing.decode
#print axioms CompactData.partner
#print axioms Paired.symmetries
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
