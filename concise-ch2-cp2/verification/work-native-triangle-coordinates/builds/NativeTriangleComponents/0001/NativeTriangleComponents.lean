import NativeTriangleDecompose

/-! Both coordinates are half traces, one before rotation and the other after it. Conjugating the scalar exchanges the two frames. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


variable (p : Spine Q e f o)
include p

theorem Cartesian.conjugate (c : Abelian Q e f) (ai : Adjoint Q e f i j)
    (d : Cartesian Q e f i x a b) (ax : Adjoint Q e f x y) : Cartesian Q e f j y a b := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,ib,au⟩ := d.value
  obtain ⟨_,jb⟩ := p.product ai.1 d.imagPart.1
  obtain ⟨_,av⟩ := ops.sum_exists p.origin d.realPart.1 (product_axis jb)
  have v := d.realPart.add p (ai.product p d.imagPart ib (c jb)) au av
  exact ⟨d.realPart,d.imagPart,_,jb,adjoint_unique p v ax ▸ av⟩

theorem Cartesian.trace (c : Abelian Q e f) (phase : AxialPhase Q e f o i)
    (d : Cartesian Q e f i x a b) : HalfTrace Q e f x a := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨j,ai,_,n⟩ := phase
  obtain ⟨_,ib,au⟩ := d.value
  obtain ⟨_,jb⟩ := p.product ai.1 d.imagPart.1
  obtain ⟨_,av⟩ := ops.sum_exists p.origin d.realPart.1 (product_axis jb)
  obtain ⟨_,aa⟩ := ops.sum_exists p.origin d.realPart.1 d.realPart.1
  have v := d.realPart.add p (ai.product p d.imagPart ib (c jb)) au av
  have z := p.right_dist n ib jb (p.times_zero_left d.imagPart.1)
  exact ⟨_,_,v,p.plus_medial au av aa z (ops.plus_zero aa.1 p.origin),aa⟩

theorem Cartesian.rotate (c : Abelian Q e f) (ai : Adjoint Q e f i j)
    (ij : Times Q e f i j e) (d : Cartesian Q e f i x a b) (xj : Times Q e f x j y) :
    Cartesian Q e f j y b a := by
  obtain ⟨_,ib,au⟩ := d.value
  obtain ⟨_,ja⟩ := p.product ai.1 d.realPart.1
  exact ⟨d.imagPart,d.realPart,_,ja,(Seed.moves p.incidence p.moves).commute p.origin
    (p.left_dist au ja (p.inverse_undo (c ij) ib) (c xj))⟩

theorem Cartesian.components (c : Abelian Q e f) (ai : Adjoint Q e f i j)
    (ij : Times Q e f i j e) (s : Plus Q e f i j o) (xj : Times Q e f x j y) :
    Cartesian Q e f i x a b ↔ HalfTrace Q e f x a ∧ HalfTrace Q e f y b := by
  have phase : AxialPhase Q e f o i := ⟨_,ai,ij,s⟩
  have go {a b} (d : Cartesian Q e f i x a b) :=
    And.intro (d.trace p c phase) ((d.rotate p c ai ij xj).trace p c (phase_reverse p ai ij s))
  refine ⟨go,?_⟩
  rintro ⟨r,t⟩
  obtain ⟨_,_,d⟩ := cartesian_exists p c phase (product_axes xj).1
  obtain ⟨u,v⟩ := go d
  obtain rfl := u.unique p r
  obtain rfl := v.unique p t
  exact d

theorem Cartesian.unique (c : Abelian Q e f) (phase : AxialPhase Q e f o i)
    (d : Cartesian Q e f i x a b) (g : Cartesian Q e f i x r s) : a=r ∧ b=s := by
  obtain ⟨_,ai,ij,z⟩ := phase
  obtain ⟨_,xj⟩ := p.product d.radial ai.1
  obtain ⟨u,v⟩ := (Cartesian.components p c ai ij z xj).mp d
  obtain ⟨m,n⟩ := (Cartesian.components p c ai ij z xj).mp g
  exact ⟨u.unique p m,v.unique p n⟩

#print axioms Cartesian.conjugate
#print axioms Cartesian.trace
#print axioms Cartesian.rotate
#print axioms Cartesian.components
#print axioms Cartesian.unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
