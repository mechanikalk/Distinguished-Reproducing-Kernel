import NativeTableResponseDeterminacy

/-! On a fixed incidence with the same unit, the complete table is determined by its set of possible labels at one entry. No functionality or measured length is used. -/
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

theorem advance_under (g : Equivalent Q P) (m : Advance Q e U V x y) : Advance P e U V x y := by
  obtain ⟨r,_,_,u,v,s⟩ := m
  exact ⟨(g.radial _ _).mp r,_,_,u,v,(g.sum _ _ _).mp s⟩

theorem path_under (g : Equivalent Q P) (m : Path Q e U V z t) : Path P e U V z t :=
  m (fun x y => Path P e U V x y) (start _ _ _ _).path
    (fun _ _ _ _ r s v => r.next (s.imp (advance_under g) (advance_under g)) (advance_under g v))

theorem MotionData.rigid (d : MotionData K e f o) (l : MotionData L e g i)
    (same : Equivalent (KernelEdges K) (KernelEdges L)) :
    Agree K L ↔ ∀ z, K e e z ↔ L e e z := by
  refine ⟨fun h => h e e,?_⟩
  intro eq x y z
  obtain ⟨_,r,h,_⟩ := pair_value d.spine x y
  obtain ⟨_,u,ua⟩ := d.spine.moves.dilations _ r
  exact (d.column h u ua z).trans ((exists_congr fun t =>
    and_congr (eq t) ⟨path_under same,path_under same.reverse⟩).trans
    (l.column ((same.pairing _ _ _ _).mp h) ((same.dilation _).mp u) ua z).symm)

#print axioms advance_under
#print axioms path_under
#print axioms MotionData.rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
