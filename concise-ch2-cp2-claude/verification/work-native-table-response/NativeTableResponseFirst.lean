import NativeTableResponseDepth
import NativeTableResponseTime

/-! The compact form before cubing has the same incidence and respects
the same probes. It synchronizes at the first step. The measured unit
response rules out this earlier stopping point. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Generation
open NativeIncidencePlane (Origin Radial Plus)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q U V : X → X → Prop} {e f o x z t : X}
variable (p : Spine Q e f o)
include p

theorem first_constant :
    ConstantRow (Projective.form Q e true) x z ↔ Origin Q x ∧ z=e := by
  have m := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have eo := m.plus_zero (.inl rfl) p.origin
  have row : ConstantRow (Projective.form Q e true) o e := by
    intro y
    refine ⟨o,⟨zero_axis p.origin,?_⟩,(add _ _ _).mpr eo⟩
    exact fun _ _ _ => ⟨fun h => (p.origin _ h).elim,fun h => (p.origin _ h).elim⟩
  constructor
  · intro c
    obtain rfl := adjoint_unique p (form_hermitian p (row x) (c o)) (adjoint_unit p)
    refine ⟨?_,rfl⟩
    intro y hit
    obtain ⟨_,g,s⟩ := c y
    obtain rfl := m.cancel p.origin ((add _ _ _).mp s) eo
    exact p.origin _ (p.symmetric ((pair_hit p g).mp hit))
  · rintro ⟨h,rfl⟩
    exact (p.pin h).symm ▸ row

theorem first_edges (a : Anchor Q e) :
    Equivalent Q (KernelEdges (Projective.form Q e true)) := by
  intro x y
  have add := p.incidence.projective_plus p.moves
  constructor
  · intro hit
    obtain ⟨_,r,g,_⟩ := pair_value p x y
    obtain ⟨_,hz,s⟩ := (anchor_edge p.incidence p.moves a r).mp ((pair_hit p g).mp hit)
    exact ⟨_,e,⟨_,g,(add _ _ _).mpr s⟩,(first_constant p).mpr ⟨hz,rfl⟩⟩
  · rintro ⟨_,_,⟨_,g,s⟩,c⟩
    exact (pair_hit p g).mpr ((anchor_edge p.incidence p.moves a g.1).mpr
      ⟨_,((first_constant p).mp c).1,(add _ _ _).mp s⟩)

theorem first_probes : PreservesProbes Q (Projective.form Q e true) := by
  intro x y u v same z
  exact exists_congr fun _ => and_congr (probe_pair p same _) Iff.rfl

theorem first_step (a : Anchor Q e) (two : Plus Q e f e e t) :
    Run Q e U V z t ↔ Advance Q e U V e z := by
  have me := depth_unit p
  have prod := p.unit_left two.1
  have fresh : NoReturn Q e := no_return p a
  constructor
  · intro run
    obtain ⟨_,prev,step⟩ := run.peel p fresh two me prod
    exact prev.initial p fresh two ▸ step
  · intro step
    exact (start Q e V U).next step ((depth_advance p two me).mpr prod)

theorem first_sync (a : Anchor Q e) : Synchronizes Q e (Projective.form Q e true) := by
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  obtain ⟨t,two⟩ := m.sum_exists p.origin one one
  intro U V x y k u v ux vk ry same z
  obtain ⟨_,adj⟩ := adjoint_exists p ry
  obtain rfl := (probe_equal p (line_pair p one adj (p.unit_left adj.1))
    (probe_unit p (v.ray vk))).mp same
  obtain ⟨_,xk⟩ := p.product (u.ray ux) adj.1
  obtain ⟨h,ea⟩ := m.sum_exists p.origin one (product_axis xk)
  have g : Projective.form Q e true x y h :=
    ⟨_,line_pair p (u.ray ux) adj xk,(p.incidence.projective_plus p.moves _ _ _).mpr ea⟩
  have run := (first_step (U:=U) (V:=V) (z:=z) p a two).trans
    (advance_iff p u v ux vk xk ea one)
  constructor
  · intro j
    obtain ⟨_,_,_,unique⟩ := form_value p true x y
    exact ⟨t,p.unit_form two,run.mpr (((unique _ g).trans (unique _ j).symm) ▸ p.unit_right ea.1)⟩
  · rintro ⟨_,j,r⟩
    obtain ⟨_,_,_,unique⟩ := form_value p true e e
    obtain rfl := (unique _ j).trans (unique _ (p.unit_form two)).symm
    exact p.incidence.rays.single (p.unit_right ea.1) (run.mp r) ▸ g

theorem first_not_sample (a : Anchor Q e) : ¬ Sample Q e f (Projective.form Q e true) := by
  intro test
  have me := depth_unit p
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin me.radial me.radial
  obtain ⟨_,sq⟩ := p.product two.1 two.1
  obtain ⟨_,cu⟩ := p.product (product_axis sq) two.1
  have fresh : NoReturn Q e := no_return p a
  have nh := fresh me ((p.incidence.projective_plus p.moves _ _ _).mpr two)
  have eq := ((sample_iff p two sq cu).mp test h).mp (p.unit_form two)
  have bad := p.cancel_right nh (eq.symm ▸ cu) (p.unit_left two.1)
  exact marked_double_ne_unit p fresh two (mark_add p me me two) (bad ▸ sq)

#print axioms first_constant
#print axioms first_edges
#print axioms first_probes
#print axioms first_step
#print axioms first_sync
#print axioms first_not_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
