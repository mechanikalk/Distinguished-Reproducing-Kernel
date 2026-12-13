import NativeIntrinsicTestAlign
import NativeIntrinsicTestMarked
import NativeIntrinsicTestFixed

/-! An exact symmetry test for an entire compact comparison graph. It suffices to preserve incidence and the labels on the origin row. This also preserves measurements for the opposite sign. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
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
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
include h vA

theorem marked_metric (d : Bridge Q Q D) (c : CentralLabels A D o)
    (l : D x u) (r : D y v) (sign : Bool) (q t : X) :
    metric Q e sign x y q t ↔ metric Q e sign u v q t := by
  have p := h.spine
  obtain ⟨S,s,k,ke⟩ := axes_align h d
  have b := form_to_reading h vA s
  have co : CentralLabels A (Chain D S) o := by
    rintro _ _ ⟨_,dx,sy⟩ z
    exact (c dx z).trans (b.2.2 (p.bridge_pin (form_bridge p h.anchor s)) sy z)
  have fix := (marked_iff h vA k ke).mp co
  obtain ⟨i,su⟩ := s.1 u
  obtain ⟨j,sv⟩ := s.1 v
  have di : Chain D S x i := ⟨_,l,su⟩
  have dj : Chain D S y j := ⟨_,r,sv⟩
  refine Iff.trans ?_ (axes_metric p s su sv sign q t).symm
  constructor
  · intro m
    obtain ⟨dq,dt⟩ := square_metric p h.anchor k ke (fun sq => fix _ sq) sign m
    exact (carry_metric p p k ke sign di dj dq dt).mp m
  intro m
  obtain ⟨dq,dt⟩ := square_metric p h.anchor k.flip ke (fun sq => fix _ sq) sign m
  exact (carry_metric p p k ke sign di dj dq dt).mpr m

theorem marked_symmetry (D : X → X → Prop) :
    Transport A D ↔ Bridge Q Q D ∧ CentralLabels A D o := by
  constructor
  · intro b
    have k := reading_bridge h vA b
    exact ⟨k,fun dx z => b.2.2 (h.spine.bridge_pin k) dx z⟩
  rintro ⟨d,c⟩
  refine transport_measurement vA d.left d.right ?_
  intro x y u v l r q t
  exact (h.arithmetic.compact _ _ _ _).trans
    ((marked_metric h vA d c l r true q t).trans (h.arithmetic.compact _ _ _ _).symm)

theorem graph_metric (b : Transport A D) (l : D x u) (r : D y v)
    (sign : Bool) (q t : X) : metric Q e sign x y q t ↔ metric Q e sign u v q t := by
  obtain ⟨d,c⟩ := (marked_symmetry h vA D).mp b
  exact marked_metric h vA d c l r sign q t

theorem graph_transport (vB : RowGraph Q e f o B) (b : Transport A D) : Transport B D := by
  refine transport_measurement vB b.1 b.2.1 ?_
  intro x y u v l r q t
  exact (h.arithmetic.compact _ _ _ _).trans
    ((graph_metric h vA b l r true q t).trans (h.arithmetic.compact _ _ _ _).symm)

theorem graph_symmetries (vB : RowGraph Q e f o B) (D : X → X → Prop) :
    Transport A D ↔ Transport B D :=
  ⟨graph_transport h vA vB,graph_transport h vB vA⟩

#print axioms marked_metric
#print axioms marked_symmetry
#print axioms graph_metric
#print axioms graph_transport
#print axioms graph_symmetries
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
