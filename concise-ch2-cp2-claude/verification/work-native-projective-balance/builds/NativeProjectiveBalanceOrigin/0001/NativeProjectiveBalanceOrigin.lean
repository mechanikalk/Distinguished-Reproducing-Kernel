import NativeProjectiveBalanceLocal

/-! The positive last step alone separates zero outputs and fixes the origin label. No normalization of incidence is used. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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

variable (d : Partial K e f o)
include d

theorem Partial.zero (k : K o e z) : z=e := by
  have p := d.spine
  have one : Radial (KernelEdges K) e e := .inl rfl
  have sum := (Seed.moves p.incidence p.moves).plus_zero one p.origin
  obtain ⟨_,_,_,_,path,last,_⟩ := d.2.2 _ (zero_axis p.origin) _ k
  have init := path (fun i _ => i=e) rfl
    (fun _ _ _ _ prev st _ =>
      (p.incidence.rays.single ((step_iff d.1 sum).mp st) (p.unit_left (product_axes ((step_iff d.1 sum).mp st)).2)).trans prev)
  exact (p.incidence.rays.single ((step_iff d.1 sum).mp last)
    (p.unit_left (product_axes ((step_iff d.1 sum).mp last)).2)).trans init

theorem Partial.zero_iff (sum : Plus (KernelEdges K) e f e x b) (k : K x e z) :
    Origin (KernelEdges K) z ↔ Origin (KernelEdges K) b := by
  have p := d.spine
  obtain ⟨_,_,_,_,path,last,_⟩ := d.2.2 _ ((join_iff p).mpr sum).2.1 _ k
  have r := (step_iff d.1 sum).mp last
  constructor
  · intro hz
    refine (p.split sum.1).resolve_right fun nb => ?_
    have init := path (fun i _ => ¬ Origin (KernelEdges K) i) p.unit
      (fun _ _ _ _ n st _ => p.product_nonzero nb n ((step_iff d.1 sum).mp st))
    exact p.product_nonzero nb init r hz
  · intro h
    obtain rfl := p.pin h
    exact (p.incidence.rays.single (p.times_zero_left (product_axes r).2) r) ▸ p.origin

theorem Partial.constant (row : ConstantRow K x z) : x=o ∧ z=e := by
  have p := d.spine
  have unit := d.zero ((d.column (pair_origin p x) z).mp (row o))
  obtain rfl := unit
  refine ⟨p.pin ?_,rfl⟩
  obtain ⟨_,u,g,xu,ru,_⟩ := d.1.along.2 x
  apply (g.bridge.origin xu).mpr
  refine (p.split ru).resolve_right fun nu => ?_
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (.inl rfl) (zero_axis p.origin)
  obtain ⟨_,rv,prod,_⟩ := p.divide_left ru nu ((join_iff p).mpr sum).2.1
  obtain ⟨y,j⟩ := adjoint_exists p rv
  obtain ⟨_,sy⟩ := g.2.1 y
  have k := (d.column (line_pair p ru (j.reverse p) prod) e).mp ((g.2.2 xu sy e).mp (row _))
  exact p.unit ((d.zero_iff sum k).mpr p.origin)

#print axioms Partial.zero
#print axioms Partial.zero_iff
#print axioms Partial.constant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
