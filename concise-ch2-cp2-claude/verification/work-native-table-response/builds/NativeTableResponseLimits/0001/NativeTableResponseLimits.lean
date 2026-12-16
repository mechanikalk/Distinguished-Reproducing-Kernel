import NativeTableResponseObservations

/-! Two different obstructions on the original point carrier. The uncubed table even satisfies the synchronized motion condition and every order choice. -/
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

theorem first_observations (d : PencilData K e f o) :
    SameObservations K (Projective.form (KernelEdges K) e true) := by
  have p := d.spine
  obtain ⟨t,u⟩ := first_motions p d.anchor d.comm d.agree
  exact observations (first_edges p d.anchor)
    (fun _ _ => d.constant.trans (first_constant p).symm) t u

theorem first_distinct (d : PencilData K e f o) :
    ¬ Agree K (Projective.form (KernelEdges K) e true) := by
  intro eq
  obtain ⟨⟨_,k⟩,val⟩ := (free_iff.mpr d).2.2.2
  exact first_not_sample d.spine d.anchor ⟨⟨_,(eq e e _).mp k⟩,
    fun _ h => val _ ((eq e e _).mpr h)⟩

theorem PencilData.first_alternative (d : PencilData K e f o) :
    ∃ J, SameObservations K J ∧ (∀ x y, AxisValue (KernelEdges K) e (J x y)) ∧
    Site (KernelEdges J) e f o J ∧ Uncalibrated J e f o ∧
    ¬ Agree K J ∧ ¬ Sample (KernelEdges J) e f J ∧
    ∀ g i j, ¬ PencilData J g i j := by
  have same := first_observations d
  obtain ⟨u,miss⟩ := first_uncalibrated d.spine d.anchor d.comm
  exact ⟨_,same,form_value d.spine true,d.change same,u,first_distinct d,
    fun s => miss ⟨u.1,u.2.1,u.2.2.1,s⟩,first_not_data d.spine d.anchor⟩

theorem PencilData.inverted (d : PencilData K e f o) :
    let L := Flipped (KernelEdges K) e K
    SameObservations K L ∧ (∀ x y, AxisValue (KernelEdges K) e (L x y)) ∧
    Site (KernelEdges L) e f o L ∧ Agree (Flipped (KernelEdges K) e L) K ∧
    (∃ z, K e e z ∧ ¬ L e e z) ∧ ∀ g i j, ¬ PencilData L g i j := by
  have p := d.spine
  obtain ⟨v,t,u,m,g⟩ := flipped_same p d.anchor d.comm d.agree
  have s := observations t u m g
  have value (x y) : AxisValue (KernelEdges K) e (K x y) := by
    obtain ⟨_,r,h,one⟩ := dual_value p d.anchor d.comm true x y
    exact ⟨_,r,(d.agree _ _ _).mpr h,fun _ k => one _ ((d.agree _ _ _).mp k)⟩
  exact ⟨s,v,d.change s,flipped_twice p value,flipped_witness p d.anchor d.agree,
    fun _ _ _ k => flipped_distinct p d.anchor d.comm d.agree (d.unique k s).2.2⟩

#print axioms first_observations
#print axioms first_distinct
#print axioms PencilData.first_alternative
#print axioms PencilData.inverted
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
