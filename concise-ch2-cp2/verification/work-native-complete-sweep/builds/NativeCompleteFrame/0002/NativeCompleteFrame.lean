import NativeCompleteOrbit

/-! Transitivity on ordered perpendicular pairs of normal points. -/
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

/- Right multiplication of the second coordinate preserves the pairing when
   the multiplier times its adjoint is the unit. No commuting step is needed. -/
def TurnSecond (Q : X → X → Prop) (e f b x u : X) :=
  ∃ l t r, Grid Q e f l t x ∧ Times Q e f t b r ∧ Grid Q e f l r u

theorem turn_second (p : Spine Q e f o) (adj : Adjoint Q e f b k)
    (unit : Times Q e f b k e) : ProbeSymmetry Q (TurnSecond Q e f b) := by
  have rb := (product_axes unit).1
  have live := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr unit) p.unit).1
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨_,_,gx⟩ := p.cover x
    obtain ⟨_,m⟩ := p.product gx.2.1 rb
    obtain ⟨_,gu⟩ := p.incidence.make p.moves gx.1 (product_axis m)
    exact ⟨_,_,_,_,gx,m,gu⟩
  · intro u
    obtain ⟨_,_,gu⟩ := p.cover u
    obtain ⟨_,rt,m,_⟩ := p.divide_right rb live gu.2.1
    obtain ⟨_,gx⟩ := p.incidence.make p.moves gu.1 rt
    exact ⟨_,_,_,_,gx,m,gu⟩
  rintro x y u v ⟨_,_,_,gx,xb,gu⟩ ⟨_,_,_,gy,yb,gv⟩
  obtain ⟨_,s⟩ := adjoint_exists p gy.1
  obtain ⟨_,t⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,m⟩ := p.product gx.1 s.1
  obtain ⟨_,n⟩ := p.product gx.2.1 t.1
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis m) (product_axis n)
  obtain ⟨_,kt⟩ := p.product adj.1 t.1
  have undo := p.associate xb unit (p.unit_right gx.2.1)
  have lhs := pair_grid p gx gy s t m n sum
  have rhs := pair_grid p gu gv s (t.product p adj yb kt) m (mul_chain p undo kt n) sum
  exact (probe_equal p lhs rhs).mpr rfl

theorem second_action (p : Spine Q e f o) (a : Anchor Q e)
    (k : Agree K (Dual Q e true)) (v : Normal Q y) (r : Same Q e o y) :
    ∃ D, Transport K D ∧ D e e ∧ D f y := by
  obtain ⟨u,b,gy⟩ := p.cover y
  have hu := p.silent gy.1 (link r (flip gy.2.2.1))
  subst u
  obtain ⟨_,adj⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,bb⟩ := p.product gy.2.1 adj.1
  have ops := Seed.moves p.incidence p.moves
  have yy := pair_grid p gy gy (adjoint_zero p) adj (p.times_zero_left (zero_axis p.origin))
    bb (ops.commute p.origin (ops.plus_zero (product_axis bb) p.origin))
  have unit := pair_unique p yy (normal_pair p a v)
  have act := turn_second p adj (unit ▸ bb)
  have ge := p.row_zero (show Radial Q e e from .inl rfl)
  exact ⟨_,⟨act.1,act.2.1,fun l m => dual_probes p true k _ _ _ _ (act.2.2 l m)⟩,
    ⟨_,_,_,ge,p.times_zero_left gy.2.1,ge⟩,⟨_,_,_,p.incidence.mark p.origin,p.unit_left gy.2.1,gy⟩⟩

theorem pair_action (d : Datum K e f o) (u : Normal (KernelEdges K) x)
    (v : Normal (KernelEdges K) y) (r : Same (KernelEdges K) x o y) :
    ∃ D, Transport K D ∧ D e x ∧ D f y := by
  obtain ⟨_,g,ex⟩ := (label_orbit d x).mpr u
  obtain ⟨_,ty⟩ := g.2.1 y
  obtain ⟨p,a,_,k⟩ := datum_iff.mp d
  have m := g.bridge
  have ht := normal_image m.flip ty v
  have silent := m.flip.same ex (p.bridge_pin m.flip) ty r
  obtain ⟨_,l,ee,ft⟩ := second_action p a k ht silent
  exact ⟨_,label_chain l g,⟨_,ee,ex⟩,⟨_,ft,ty⟩⟩

#print axioms TurnSecond
#print axioms turn_second
#print axioms second_action
#print axioms pair_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
