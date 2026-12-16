import NativeIntrinsicTestDual

/-! A bridge within rays acts in parallel. A norm-one scaling is an incidence bridge even if its two ordered factors need to stay on opposite sides. -/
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

def PhaseImage (Q : X → X → Prop) (e x : X) :=
  ∃ D, Bridge Q Q D ∧ (∀ {a b}, D a b → Radial Q a b) ∧
    D e x ∧ ∃ y, D x y ∧ HalfTurn Q e y

theorem phase_parallel (p : Spine Q e f o) (d : Bridge Q Q D)
    (r : ∀ {a b}, D a b → Radial Q a b) : Generation.Parallel Q D := by
  refine ⟨d.left,d.right,?_⟩
  intro k x y u v nk dx dy
  obtain ⟨l,dk⟩ := d.left k
  have nl : ¬ Origin Q l := fun h => nk ((d.origin dk).mpr h)
  exact (bridge_pencil d dk dx dy).trans
    (p.aligned_probe nk nl ⟨l,r dk,fun _ => Iff.rfl⟩ u v).symm

theorem phase_radial (p : Spine Q e f o) (m : Generation.Parallel Q M)
    (mo : M o o) (d : Bridge Q Q M) :
    Bridge Q Q (fun a b => Radial Q a b ∧ SaturateRows Q M a b) := by
  have b := saturate_bridge p.symmetric d
  refine ⟨?_,?_,fun a b' => b.edge a.2 b'.2⟩
  · intro x
    obtain ⟨_,me⟩ := m.total e
    obtain ⟨_,mx⟩ := m.total x
    obtain ⟨_,_,_,t,_,v,s⟩ := move_scale p m mo me mx
    exact ⟨_,t.ray v,_,mx,fun k => (s k).symm⟩
  intro y
  have n := parallel_reverse m
  obtain ⟨_,ne⟩ := n.total e
  obtain ⟨z,my⟩ := m.onto y
  obtain ⟨_,_,w,t,_,v,s⟩ := move_scale p n mo ne my
  obtain ⟨_,mw⟩ := m.total w
  refine ⟨w,swap_radial (t.ray v),_,mw,?_⟩
  intro k
  obtain ⟨_,mk⟩ := d.right k
  exact (d.edge mw mk).symm.trans ((s _).trans (d.edge my mk))

theorem unit_parallel_bridge (p : Spine Q e f o) (anc : Anchor Q e)
    (m : Generation.Parallel Q M) (mo : M o o) (mx : M e x)
    (adj : Adjoint Q e f x y) (norm : Times Q e f x y e) : Bridge Q Q M := by
  have nx : ¬ Origin Q x := by
    intro hx
    obtain rfl := p.pin hx
    exact p.unit (p.incidence.rays.single (p.times_zero_left adj.1) norm ▸ p.origin)
  have live := adj.live p nx
  have hit {a b} (ra : Radial Q e a) (s : Plus Q e f e a b) : Q e a ↔ Origin Q b := by
    refine (anchor_edge p.incidence p.moves anc ra).trans ⟨?_,fun h => ⟨_,h,s⟩⟩
    rintro ⟨_,h,t⟩
    exact p.incidence.single p.moves t s ▸ h
  refine ⟨m.total,m.onto,?_⟩
  intro a b u v ma mb
  obtain ⟨q,rq,pq,_⟩ := pair_value p a b
  obtain ⟨_,xq⟩ := p.product adj.radial rq
  obtain ⟨_,z⟩ := p.product (product_axis xq) adj.1
  have pz := pair_move p m m mo mo mx mx adj ma mb pq xq z
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) rq
  obtain ⟨_,xs⟩ := p.product adj.radial s.1
  obtain ⟨_,w⟩ := p.product (product_axis xs) adj.1
  have t := p.right_dist (p.left_dist s (p.unit_right adj.radial) xq xs) norm z w
  refine ((pair_hit p pq).trans (hit rq s)).trans (Iff.trans ?_
    ((pair_hit p pz).trans (hit (product_axis z) t)).symm)
  rcases p.split s.1 with h|h
  · obtain rfl := p.pin h
    obtain rfl := p.incidence.rays.single xs (p.times_zero_right adj.radial)
    exact ⟨fun _ => p.incidence.rays.single (p.times_zero_left adj.1) w ▸ p.origin,fun _ => p.origin⟩
  exact ⟨fun g => (h g).elim,fun g => (p.product_nonzero (p.product_nonzero nx h xs) live w g).elim⟩

theorem phase_image_iff (p : Spine Q e f o) (anc : Anchor Q e) :
    PhaseImage Q e x ↔ ∃ y, Adjoint Q e f x y ∧ Times Q e f x y e ∧ Plus Q e f x y o := by
  have ops := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨_,d,r,dx,_,dy,h⟩
    have rx := r dx
    obtain ⟨y,a⟩ := adjoint_exists p rx
    obtain ⟨_,xy⟩ := p.product rx a.1
    have norm := pair_unique p (line_pair p rx a xy) (image_norm p anc d dx)
    obtain rfl := norm
    have xx := p.parallel_product (phase_parallel p d r) (p.bridge_pin d) dx rx dy
    obtain ⟨_,s⟩ := ops.sum_exists p.origin rx a.1
    obtain ⟨_,xs⟩ := p.product rx s.1
    have zero := p.incidence.single p.moves (p.left_dist s xx xy xs)
      (ops.commute p.origin (half_plus p (.inl rfl) h))
    have nx : ¬ Origin Q x := fun z => p.unit ((d.origin dx).mpr z)
    exact ⟨y,a,xy,cancel_factor p.incidence.rays nx (zero ▸ xs) (p.times_zero_right rx) ▸ s⟩
  rintro ⟨y,a,xy,s⟩
  have nx : ¬ Origin Q x := by
    intro hx
    obtain rfl := p.pin hx
    exact p.unit (p.incidence.rays.single (p.times_zero_left a.1) xy ▸ p.origin)
  obtain ⟨_,m,mo,mx⟩ := p.normalize a.radial nx
  obtain ⟨_,xx⟩ := p.product a.radial a.radial
  have mw := p.parallel_at m mo mx xx
  have h := half_of_sum p (ops.commute p.origin (p.left_dist s xx xy (p.times_zero_right a.radial)))
  exact ⟨_,phase_radial p m mo (unit_parallel_bridge p anc m mo mx a xy),fun d => d.1,
    ⟨a.radial,_,mx,fun _ => Iff.rfl⟩,_,⟨(p.pencil a.radial nx _).mpr (product_axis xx),
      _,mw,fun _ => Iff.rfl⟩,h⟩

#print axioms PhaseImage
#print axioms phase_parallel
#print axioms phase_radial
#print axioms unit_parallel_bridge
#print axioms phase_image_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
