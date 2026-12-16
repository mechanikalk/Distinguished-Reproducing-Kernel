import CentreBase

/-! A transverse reflection fixes precisely the first axis, up to equality
of incidence rows. Central motions therefore preserve this axis and all
its images under label-preserving transports. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis cancel_factor)
variable {X : Type} {K : X → X → X → Prop} {Q D : X → X → Prop}
variable {e f o x y : X}

theorem axis_reflection (p : Spine Q e f o) :
    ∃ M, ProbeSymmetry Q M ∧ (∀ x, Radial Q e x → M x x) ∧
      ∀ x y, M x y → SameRow Q y x → Radial Q e x := by
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨b,neg⟩ := ops.solve p.origin re (zero_axis p.origin)
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  obtain ⟨_,adj⟩ := adjoint_exists p rb
  obtain ⟨_,bb⟩ := p.product rb adj.1
  have eq := negate_factors p neg neg (adjoint_unit p) adj (p.unit_left re) bb
  refine ⟨_,turn_second p adj (eq.symm ▸ bb),fun _ rx =>
    ⟨_,_,_,p.row_zero rx,p.times_zero_left rb,p.row_zero rx⟩,?_⟩
  rintro x y ⟨a,t,r,gx,m,gy⟩ row
  obtain rfl := p.height gy gx row
  rcases p.split gx.2.1 with z|live
  · obtain rfl := p.pin z
    exact (p.aligned_axis x).mp ⟨a,gx.1,p.labels (p.row_zero gx.1) gx⟩
  have be := cancel_factor p.incidence.rays live m (p.unit_right gx.2.1)
  exact (p.not_two ⟨o,p.origin,be ▸ neg⟩).elim

theorem central_axis (s : OrbitSource K e f o) (h : CentralMotion K D)
    (rx : Radial (Links K) e x) (dx : D x y) : Radial (Links K) e y := by
  obtain ⟨M,m,fix,axis⟩ := axis_reflection s.site.2.2
  obtain ⟨v,my⟩ := m.1 y
  exact axis y v my (h.2 M ((s.transport_probes M).mpr m) dx (fix x rx) my dx)

theorem central_aligned (s : OrbitSource K e f o) (h : CentralMotion K D)
    (dx : D x y) : Aligned (Links K) x y := by
  have p := s.site.2.2
  obtain ⟨M,u,m,mx,ru,_⟩ := axes_move p s.diagonal.1.contact x
  have t := (s.transport_probes M).mpr ((probe_form_iff p).mpr m)
  obtain ⟨v,my⟩ := t.1 y
  obtain ⟨w,du⟩ := h.1.1 u
  have rw := central_axis s h ru du
  have row := h.2 M t dx mx my du
  refine four_aligned (Transport.links t).flip mx my ⟨w,?_,fun i => (row i).symm⟩
  rcases p.split ru with z|live
  · exact zero_axis ((Transport.links h.1).origin du |>.mp z)
  exact (p.pencil ru live w).mpr rw

theorem central_parallel (s : OrbitSource K e f o) (h : CentralMotion K D) :
    Generation.Parallel (Links K) D := by
  have p := s.site.2.2
  have d := Transport.links h.1
  refine ⟨d.left,d.right,?_⟩
  intro k x y u v nk dx dy
  obtain ⟨l,dk⟩ := d.left k
  have nl : ¬ Origin (Links K) l := fun z => nk ((d.origin dk).mpr z)
  exact (bridge_pencil d dk dx dy).trans
    (p.aligned_probe nk nl (central_aligned s h dk) u v).symm

#print axioms axis_reflection
#print axioms central_axis
#print axioms central_aligned
#print axioms central_parallel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
