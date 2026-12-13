import NativeStateSymmetryForm

/-! Anchors form a single incidence orbit. Move the proposed anchor onto the
marked axis, then use the parallel motion with that axial value. Its two
factors preserve the contact value in both directions by cancellation. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial Plus)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o a : X}

theorem contact_bridge (p : Spine Q e f o) (h : Anchor Q e) (ha : Anchor Q a) :
    ∃ D, Bridge Q Q D ∧ D e a := by
  obtain ⟨D,b,d,ab,rb⟩ := p.orbits.transitive a
  obtain ⟨z₀,v,hz,rv,s,t⟩ := push_anchor d ab ha
  have eq₀ := p.pin hz
  subst z₀
  have nb : ¬ Origin Q b := fun h => h _ (p.symmetric t)
  have rv' := (p.pencil rb nb _).mp rv
  have vb := (p.incidence.projective_plus p.moves _ _ _).mp ⟨rv',rb,zero_axis p.origin,s⟩
  obtain ⟨M,m,mo,mb⟩ := p.normalize rb nb
  obtain ⟨k,adj⟩ := adjoint_exists p rb
  obtain ⟨_,vk⟩ := p.product rv' adj.1
  have hv := ((adj.reverse p).at_unit p vk).mp (p.symmetric t)
  have ops := Seed.moves p.incidence p.moves
  have test {x} (rx : Radial Q e x) (hx : Q e x) : Plus Q e f e x o := by
    obtain ⟨_,hy,r⟩ := (anchor_edge p.incidence p.moves h rx).mp hx
    exact p.pin hy ▸ r
  obtain ⟨_,l,_,rl,_,hit⟩ := id h
  obtain ⟨_,bl⟩ := p.product rb rl
  have el := p.left_dist (test rl (p.symmetric hit)) (p.unit_right rb) bl (p.times_zero_right rb)
  obtain rfl := ops.cancel p.origin el (ops.commute p.origin vb)
  -- The pairing value q becomes (b q) k, with k the adjoint of b.
  have g : Bridge Q Q M := by
    refine ⟨m.total,m.onto,?_⟩
    intro x y u w mx my
    obtain ⟨q,rq,pq,_⟩ := pair_value p x y
    obtain ⟨r,br⟩ := p.product rb rq
    obtain ⟨z,rk⟩ := p.product (product_axis br) adj.1
    have pz := pair_move p m m mo mo mb mb adj mx my pq br rk
    refine (pair_hit p pq).trans (Iff.trans ?_ (pair_hit p pz).symm)
    constructor
    · intro hit
      have s' := p.left_dist (test rq hit) (p.unit_right rb) br (p.times_zero_right rb)
      obtain rfl := ops.cancel p.origin s' (ops.commute p.origin vb)
      exact p.incidence.rays.single vk rk ▸ hv
    · intro hit'
      obtain rfl := ops.cancel p.origin (test (product_axis rk) hit') (test (product_axis vk) hv)
      obtain rfl := p.cancel_right (adj.live p nb) rk vk
      obtain ⟨_,_,_,un⟩ := p.arithmetic.leftDivision rb nb (product_axis br)
      exact (un _ bl).trans (un _ br).symm ▸ (p.symmetric hit)
  -- Return from the axial image b using the reversed correspondence.
  refine ⟨fun x y => ∃ z, M x z ∧ D y z,⟨?_,?_,?_⟩,b,mb,ab⟩
  · intro x
    obtain ⟨z,mz⟩ := g.left x
    obtain ⟨y,dy⟩ := d.right z
    exact ⟨y,z,mz,dy⟩
  · intro y
    obtain ⟨z,dz⟩ := d.left y
    obtain ⟨x,mx⟩ := g.right z
    exact ⟨x,z,mx,dz⟩
  · rintro _ _ _ _ ⟨_,mx,du⟩ ⟨_,my,dv⟩
    exact (g.edge mx my).trans (d.edge du dv).symm

#print axioms contact_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
