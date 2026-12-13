import NativeTableResponseTime
import NativeTableResponseDepth
import NativeTableResponsePencil

/-! Only one geometric reference measurement at the marked diagonal is needed to select the stopping point for the synchronized motions. -/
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

theorem diagonal_exists (p : Spine Q e f o) :
    ∃ h l t, Plus Q e f e e h ∧ Times Q e f h h l ∧ Times Q e f l h t := by
  have one : Radial Q e e := .inl rfl
  obtain ⟨_,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin one one
  obtain ⟨_,sq⟩ := p.product two.1 two.1
  obtain ⟨_,cu⟩ := p.product (product_axis sq) two.1
  exact ⟨_,_,_,two,sq,cu⟩

theorem stop_iff (p : Spine Q e f o) (a : Anchor Q e) (test : Sample Q e f K) :
    (∃ t, K e e t ∧ Run Q e U V z t) ↔ Return Q e U V z := by
  obtain ⟨_,_,t,two,sq,cu⟩ := diagonal_exists p
  have eq := (sample_iff p two sq cu).mp test
  constructor
  · rintro ⟨r,k,h⟩
    exact (depth p a two sq cu).mp ((eq r).mp k ▸ h)
  · exact fun h => ⟨t,(eq _).mpr rfl,depth_forward p two sq cu h⟩

theorem timed_iff : Timed K e f o ↔ PencilData K e f o := by
  constructor
  · rintro ⟨l,probes,sync,test⟩
    have a := time_anchor l.spine probes sync test (fun _ h => h)
    exact ⟨l,probes,fun D E x y k d g u v r h z =>
      (sync D E x y k d g u v r h z).trans (stop_iff l.spine a test)⟩
  · intro d
    have test : Sample (KernelEdges K) e f K :=
      (axial_iff d.spine).mp d.2.2 e e (.inl rfl) (.inl rfl)
    exact ⟨d.1,d.2.1,fun D E x y k u v h j r s z =>
      (d.2.2 D E x y k u v h j r s z).trans (stop_iff d.spine d.anchor test).symm,test⟩

#print axioms diagonal_exists
#print axioms stop_iff
#print axioms timed_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
