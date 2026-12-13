import NativePairedActionsGround
import NativePairedActionsPair

/-! A move is witnessed by a simultaneous change of both indices. Its parameter is read off at the unit. Equality of composite relations will be literal entrywise equivalence. -/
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

def Move (K : X → X → X → Prop) (e o a x y : X) :=
  ∃ M N, Action K o M N ∧ M e a ∧ M x y

def Active (Q : X → X → Prop) (e a : X) := Radial Q e a ∧ ¬ Origin Q a

theorem action_id (K : X → X → X → Prop) (o : X) : Action K o Eq Eq := by
  have i : Generation.Parallel (KernelEdges K) Eq := by
    refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
    rintro _ _ _ _ _ _ rfl rfl
    exact Iff.rfl
  refine ⟨i,i,rfl,rfl,?_⟩
  rintro _ _ _ _ rfl rfl _
  exact Iff.rfl

theorem stay (K : X → X → X → Prop) (e o x : X) : Move K e o e x x :=
  ⟨_,_,action_id K o,rfl,rfl⟩

variable (d : Frame K e f o)
include d

theorem Frame.active (m : Move K e o a x y) : Active (KernelEdges K) e a := by
  obtain ⟨_,_,h,t,_⟩ := m
  exact ⟨d.image h t (.inl rfl),fun z => d.unit ((h.origin t).mpr z)⟩

theorem Frame.total (ha : Active (KernelEdges K) e a) (x : X) : ∃ y, Move K e o a x y := by
  obtain ⟨_,_,h,ma⟩ := d.member ha.1 ha.2
  obtain ⟨_,mx⟩ := h.rows.total x
  exact ⟨_,_,_,h,ma,mx⟩

theorem Frame.times (ha : Active (KernelEdges K) e a) (rx : Radial (KernelEdges K) e x) :
    Move K e o a x y ↔ Times (KernelEdges K) e f a x y := by
  constructor
  · rintro ⟨_,_,h,t,u⟩
    exact d.spine.parallel_product h.rows h.left t rx u
  · intro prod
    obtain ⟨_,_,h,t⟩ := d.member ha.1 ha.2
    exact ⟨_,_,h,t,d.spine.parallel_at h.rows h.left t prod⟩

theorem Frame.identity (m : Move K e o e x y) : SameRow (KernelEdges K) x y := by
  obtain ⟨_,_,j,me,mx⟩ := m
  intro z
  obtain ⟨_,r,g,_⟩ := pair_value d.spine x z
  exact (pair_hit d.spine g).trans
    (pair_hit d.spine (pair_left d.spine j.rows j.left me mx g (d.spine.unit_left r))).symm

#print axioms Move
#print axioms Active
#print axioms action_id
#print axioms stay
#print axioms Frame.active
#print axioms Frame.total
#print axioms Frame.times
#print axioms Frame.identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
