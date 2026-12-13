import NativeProjectiveBalanceWalk

/-! Any nonempty history has output zero exactly on the vanishing translated pairing. A single occupied incidence then recovers normalization, independently of the endpoint condition. -/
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

theorem reached_null (d : Frame K e f o)
    (s : Plus (KernelEdges K) e f e a b)
    (r : Reached K e f o a z t) :
    Origin (KernelEdges K) z ↔ Origin (KernelEdges K) b := by
  have p := d.spine
  obtain ⟨_,_,path,last,_⟩ := r
  have m := (step_iff d s).mp last
  constructor
  · intro hz
    refine (p.split s.1).resolve_right fun nb => ?_
    have init := path (fun i _ => ¬ Origin (KernelEdges K) i) p.unit
      (fun _ _ _ _ n st _ => p.product_nonzero nb n ((step_iff d s).mp st))
    exact p.product_nonzero nb init m hz
  · intro h
    obtain rfl := p.pin h
    exact (p.incidence.rays.single (p.times_zero_left (product_axes m).2) m) ▸ p.origin

theorem Admits.null (d : Admits K e f o) (k : K x y z)
    (g : Projective.pairing (KernelEdges K) e x y a)
    (s : Plus (KernelEdges K) e f e a b) :
    Origin (KernelEdges K) z ↔ Origin (KernelEdges K) b := by
  obtain ⟨_,_,p,r,_⟩ := d.2 _ _ _ k
  obtain rfl := pair_unique d.1.spine (d.1.test_iff.mp p) g
  exact reached_null d.1 s r

theorem Admits.silent (d : Admits K e f o) (row : ConstantRow K x z) :
    Origin (KernelEdges K) x := by
  have p := d.1.spine
  have m := Seed.moves p.incidence p.moves
  have nz := fun h => p.unit ((d.null (row o) (pair_origin p x)
    (m.plus_zero (.inl rfl) p.origin)).mp h)
  obtain ⟨_,u,g,xu,ru,_⟩ := d.1.along.2 x
  apply (g.bridge.origin xu).mpr
  refine (p.split ru).resolve_right fun nu => ?_
  obtain ⟨_,sum⟩ := m.solve p.origin (.inl rfl) (zero_axis p.origin)
  obtain ⟨_,rv,prod,_⟩ := p.divide_left ru nu ((join_iff p).mpr sum).2.1
  obtain ⟨y,j⟩ := adjoint_exists p rv
  obtain ⟨_,sy⟩ := g.2.1 y
  exact nz ((d.null ((g.2.2 xu sy _).mp (row _))
    (line_pair p ru (j.reverse p) prod) sum).mpr p.origin)

theorem Admits.anchor (d : Admits K e f o) : Anchor (KernelEdges K) e := by
  have p := d.1.spine
  have m := Seed.moves p.incidence p.moves
  obtain ⟨x,r,hit⟩ := d.1.meeting
  obtain ⟨_,_,k,row⟩ := id hit
  obtain ⟨h,s⟩ := m.sum_exists p.origin (.inl rfl) r
  obtain rfl := p.pin ((d.null k (p.unit_pair r) s).mp (d.silent row))
  exact ⟨_,x,p.origin,r,((join_iff p).mpr (m.commute p.origin s)).2.2.2,hit⟩

#print axioms reached_null
#print axioms Admits.null
#print axioms Admits.silent
#print axioms Admits.anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
