import NativeShearCommute
import NativeShearReach

/-! A single seed admits at most one label precisely when every pair does. The forced label at every pair then agrees with the grid determinant. -/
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

variable {d : X} (p : Spine Q e f o)
include p

theorem area_single (h : Area Q e f x y z) (j : Area Q e f x y w) : z=w := by
  obtain ⟨_,_,_,_,_,_,gx,gy,l,r,s⟩ := h
  exact (Seed.moves p.incidence p.moves).cancel p.origin s ((area_by_columns p gx gy l r w).mp j)

theorem generated_area (c : Commute Q) :
    Agree (GeneratedPair Q e f) (Area Q e f) := by
  intro x y z
  have a := area_stable p ((commute_abelian p).mp c)
  refine ⟨fun h => h _ a,fun v => ?_⟩
  obtain ⟨_,g⟩ := generated_total p x y
  exact area_single p (g _ a) v ▸ g

theorem generated_value (c : Commute Q) (x y : X) :
    AxisValue Q e (GeneratedPair Q e f x y) := by
  obtain ⟨_,g⟩ := generated_total p x y
  have h := generated_area p c x y
  exact ⟨_,seed_radial p g,g,fun _ t => area_single p ((h _).mp t) ((h _).mp g)⟩

theorem seed_iff : (∀ z, GeneratedPair Q e f e f z → z=e) ↔ Commute Q :=
  ⟨seed_commute p,fun c _ g => area_single p ((generated_area p c _ _ _).mp g) (unit_area p)⟩

theorem generated_iff : (∀ x y, AxisValue Q e (GeneratedPair Q e f x y)) ↔ Commute Q := by
  refine ⟨fun m => seed_commute p (fun z g => ?_),generated_value p⟩
  obtain ⟨_,_,_,single⟩ := m e f
  exact (single z g).trans (single e (generated_stable Q e f).seed).symm

#print axioms area_single
#print axioms generated_area
#print axioms generated_value
#print axioms seed_iff
#print axioms generated_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
