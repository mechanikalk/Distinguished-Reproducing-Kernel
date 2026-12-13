import NativeStateSymmetryInversion
import NativeStateSymmetryOrbit
import NativeStateSymmetryContact

/-! The intrinsic negative relation is the greatest parallel involution moving a row. Its contacts detect the normalization at any candidate unit. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def HalfTurn (Q : X → X → Prop) (x y : X) :=
  ∃ D, Turn Q D ∧ D x y

variable (p : Spine Q e f o)
include p

theorem negative_turn : Turn Q (fun x y => IntrinsicSum Q x y o) := by
  refine ⟨negate_parallel p,⟨o,p.origin,p.bridge_pin (D:=fun x y => IntrinsicSum Q x y o)
    (negate_bridge p)⟩,fun x _ z u v => (negate_square p x z).mp ⟨_,u,v⟩,?_⟩
  intro still
  obtain ⟨a,h⟩ := (negate_bridge p).left e
  have v := p.axis (.inl rfl) (x:=a) (fun y => (still e a h y).symm)
  subst a
  exact p.not_two ⟨o,p.origin,(p.incidence.projective_plus p.moves e e o).mp
    ⟨.inl rfl,.inl rfl,zero_axis p.origin,h⟩⟩

theorem turn_sum (h : Turn Q D) (v : D x y) : IntrinsicSum Q x y o := by
  obtain ⟨a,da⟩ := h.1.total e
  obtain ⟨z,hz,dz⟩ := h.2.1
  obtain ⟨w,s⟩ := (negate_bridge p).left x
  have neg := (p.incidence.projective_plus p.moves e a o).mpr (turn_value p h da)
  have eq := parallel_rows p (N:=fun x y => IntrinsicSum Q x y o) h.1
    (negate_parallel p) (p.pin hz ▸ dz)
    (p.bridge_pin (D:=fun x y => IntrinsicSum Q x y o) (negate_bridge p)) da neg.2.2.2 v s
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,_,gw⟩ := p.cover w
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gy gw eq
  obtain ⟨l,r⟩ := negate_coords p gx gw s
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
    ⟨_,_,_,_,_,_,gx,gy,l,r,p.row_zero (zero_axis p.origin)⟩

theorem half_iff (x y : X) : HalfTurn Q x y ↔ IntrinsicSum Q x y o :=
  ⟨fun ⟨_,t,d⟩ => turn_sum p t d,fun h => ⟨_,negative_turn p,h⟩⟩

theorem half_turn : Turn Q (HalfTurn Q) := by
  have n := negative_turn p
  have l : Generation.Parallel Q (HalfTurn Q) := by
    refine ⟨fun x => (n.1.total x).imp fun _ => (half_iff p _ _).mpr,
      fun y => (n.1.onto y).imp fun _ => (half_iff p _ _).mpr,
      fun h r s => n.1.compare h ((half_iff p _ _).mp r) ((half_iff p _ _).mp s)⟩
  obtain ⟨z,hz,x⟩ := n.2.1
  exact ⟨l,⟨_,hz,(half_iff p _ _).mpr x⟩,fun _ _ _ r s =>
    n.2.2.1 _ _ _ ((half_iff p _ _).mp r) ((half_iff p _ _).mp s),
    fun t => n.2.2.2 (fun a b v => t a b ((half_iff p a b).mpr v))⟩

theorem contact_iff : ContactUnit Q a ↔ Normal Q a := by
  constructor
  · rintro ⟨_,b,t,j,h⟩
    exact ⟨o,b,p.origin,negate_reverse p (turn_sum p t j),p.symmetric h⟩
  · rintro ⟨_,b,g,l,r⟩
    exact ⟨_,b,negative_turn p,negate_reverse p (p.pin g ▸ l),p.symmetric r⟩

#print axioms HalfTurn
#print axioms negative_turn
#print axioms turn_sum
#print axioms half_iff
#print axioms half_turn
#print axioms contact_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
