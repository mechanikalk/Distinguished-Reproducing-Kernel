import NativeTableResponseUncalibrated

/-! A stop at the unit would yield a universal label and make the origin incident. Every admitted positive path gives the same results for a constant first step and its fixed point. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop} {U : X → X → Prop} {h : X}

theorem Uncalibrated.nonempty (d : Uncalibrated K e f o) (k : K e e t) : t ≠ e := by
  intro eq
  have p := d.1.spine
  have ke : K e e e := eq ▸ k
  have every (x y : X) : K x y e := by
    obtain ⟨a,ra,g,_⟩ := pair_value p x y
    obtain ⟨D,m,ma⟩ := p.moves.dilations a ra
    apply (project_label p d.2.1 g).mpr
    exact (d.2.2.1 D Eq a e e m (identity_dilation _) ma rfl (.inl rfl)
      (probe_adjoint p (adjoint_unit p)) e).mpr ⟨e,ke,(start _ _ _ _).path⟩
  exact p.origin e ⟨e,e,every o e,every e⟩

theorem Uncalibrated.clock (d : Uncalibrated K e f o) :
    ∃ t, K e e t ∧ Run (KernelEdges K) e Eq Eq t t := by
  obtain ⟨z,k⟩ := d.2.2.2
  have m := identity_dilation (KernelEdges K)
  obtain ⟨t,g,r⟩ := (d.2.2.1 Eq Eq e e e m m rfl rfl (.inl rfl)
    (probe_adjoint d.1.spine (adjoint_unit d.1.spine)) z).mp k
  exact ⟨t,g,r.clock⟩

theorem Uncalibrated.fixed (d : Uncalibrated K e f o)
    (rx : Radial (KernelEdges K) e x) (plus : Plus (KernelEdges K) e f e x h)
    (sq : Times (KernelEdges K) e f h h h) : K x e h := by
  have p := d.1.spine
  obtain ⟨U,m,ux⟩ := p.moves.dilations x rx
  have id := identity_dilation (KernelEdges K)
  have adv {a b} (ra : Radial (KernelEdges K) e a) (prod : Times (KernelEdges K) e f h a b) :=
    (advance_iff p m id ux rfl (p.unit_right rx) plus ra).mpr prod
  obtain ⟨t,g,r⟩ := d.clock
  let P := fun b => b=e ∨ Path (KernelEdges K) e U Eq h b
  have path : P t := by
    refine r (fun _ _ _ b => P b) (fun _ _ => .inl rfl) ?_
    intro _ _ _ b _ j prev _ tick
    apply Or.inr
    rcases prev with eq|path
    · obtain rfl := eq
      exact (start _ _ _ _).path.next (.inl (adv (.inl rfl) (p.unit_right plus.1))) tick
    · exact path.next (.inl (adv plus.1 sq)) tick
  exact (d.2.2.1 U Eq x e e m id ux rfl (.inl rfl)
    (probe_adjoint p (adjoint_unit p)) h).mpr
      ⟨t,g,path.elim (fun eq => (d.nonempty g eq).elim) (fun r => r)⟩

theorem Uncalibrated.row (d : Uncalibrated K e f o) : ConstantRow K o e := by
  intro y
  have p := d.1.spine
  have m := Seed.moves p.incidence p.moves
  have one : Radial (KernelEdges K) e e := .inl rfl
  have ro : Radial (KernelEdges K) e o := zero_axis p.origin
  have r : Projective.pairing (KernelEdges K) e o y o :=
    ⟨ro,fun _ _ _ => ⟨fun t => (p.origin _ t).elim,fun t => (p.origin _ t).elim⟩⟩
  exact (project_label p d.2.1 r).mpr
    (d.fixed ro (m.plus_zero one p.origin) (p.unit_right one))

theorem Uncalibrated.anchor (d : Uncalibrated K e f o) : Anchor (KernelEdges K) e := by
  have p := d.1.spine
  have m := Seed.moves p.incidence p.moves
  have one : Radial (KernelEdges K) e e := .inl rfl
  have ro : Radial (KernelEdges K) e o := zero_axis p.origin
  obtain ⟨x,sum⟩ := m.solve p.origin one ro
  have neg := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin sum)
  have value := d.fixed neg.1 sum (p.times_zero_right ro)
  exact ⟨o,x,p.origin,neg.1,neg.2.2.2,o,e,value,d.row⟩

#print axioms Uncalibrated.nonempty
#print axioms Uncalibrated.clock
#print axioms Uncalibrated.fixed
#print axioms Uncalibrated.row
#print axioms Uncalibrated.anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
