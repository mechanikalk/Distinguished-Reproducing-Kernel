import NativeTransposeDual

/-! A shift along a pencil and a centered parallel act on arbitrary points. -/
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

def PointShift (Q : X → X → Prop) (o a x y : X) :=
  ∃ k M, ¬ Origin Q k ∧ AlongPencil Q k M ∧ M o a ∧ M x y

def PointScale (Q : X → X → Prop) (e o a x y : X) :=
  (a=o ∧ y=o) ∨ ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e a ∧ M x y

theorem point_shift (p : Spine Q e f o) (a x y : X) :
    PointShift Q o a x y ↔ IntrinsicSum Q a x y := by
  constructor
  · rintro ⟨_,_,n,m,r,s⟩
    exact along_adds p n m r s
  intro h
  obtain ⟨_,_,n,m,r,s⟩ := (by_slides p).mpr h
  exact ⟨_,_,n,slide_relation m,r,s⟩

theorem parallel_saturate (m : Generation.Parallel Q M) :
    Generation.Parallel Q (SaturateRows Q M) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨_,v⟩ := m.total x
    exact ⟨_,_,v,fun _ => Iff.rfl⟩
  · intro y
    obtain ⟨_,v⟩ := m.onto y
    exact ⟨_,_,v,fun _ => Iff.rfl⟩
  rintro k _ _ u v nk ⟨b,mx,bu⟩ ⟨c,my,cv⟩
  have l : Same Q k b u := fun w _ => bu w
  have r : Same Q k c v := fun w _ => cv w
  exact (m.compare nk mx my).trans
    ⟨fun t => link (flip l) (link t r),fun t => link l (link t (flip r))⟩

theorem point_scale (p : Spine Q e f o) (a x y : X) :
    PointScale Q e o a x y ↔ ProjectiveScale Q e a x y := by
  obtain ⟨_,_,gx⟩ := p.cover x
  constructor
  · rintro (⟨rfl,rfl⟩|⟨_,m,mo,ma,mx⟩)
    · exact (p.incidence.projective_scale p.moves _ _ _).mpr
        ⟨zero_axis p.origin,_,_,_,_,gx,p.times_zero_left gx.1,
          p.times_zero_left gx.2.1,p.row_zero (zero_axis p.origin)⟩
    exact move_scale p m mo ma mx
  intro s
  obtain ⟨_,_,ab,ac,gy⟩ := scaled_axes p gx s
  rcases p.split s.1 with ha|na
  · obtain rfl := p.pin ha
    obtain rfl := p.incidence.rays.single ab (p.times_zero_left gx.1)
    obtain rfl := p.incidence.rays.single ac (p.times_zero_left gx.2.1)
    exact .inl ⟨rfl,p.pin (fun w t => p.origin w ((p.labels gy (p.row_zero (zero_axis p.origin)) w).mp t))⟩
  obtain ⟨_,m,mo,ma⟩ := p.normalize s.1 na
  obtain ⟨_,mx⟩ := m.total x
  obtain ⟨_,_,ab',ac',gu⟩ := scaled_axes p gx (move_scale p m mo ma mx)
  obtain rfl := p.incidence.rays.single ab ab'
  obtain rfl := p.incidence.rays.single ac ac'
  exact .inr ⟨_,parallel_saturate m,⟨_,mo,fun _ => Iff.rfl⟩,
    ⟨_,ma,fun _ => Iff.rfl⟩,_,mx,p.labels gu gy⟩

#print axioms PointShift
#print axioms PointScale
#print axioms point_shift
#print axioms parallel_saturate
#print axioms point_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
