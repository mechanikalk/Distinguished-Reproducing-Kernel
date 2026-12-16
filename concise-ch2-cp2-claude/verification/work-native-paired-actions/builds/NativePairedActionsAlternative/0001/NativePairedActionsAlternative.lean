import NativePairedActionsRecover

/-! Paired symmetries and the frame tests cannot distinguish the compact
form itself from its cube. The inverse relation of the two axis images
forces preservation of the original pairing before cubing. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Generation
variable {X : Type} {K : X → X → X → Prop} {e f o : X}

theorem first_actions (d : Datum K e f o) (M N : X → X → Prop) :
    Action K o M N ↔ Action (Projective.form (KernelEdges K) e true) o M N := by
  obtain ⟨p,a,c,k⟩ := datum_iff.mp d
  have edges := first_edges p a
  constructor
  · intro h
    refine ⟨parallel_under edges h.rows,parallel_under edges h.cols,h.left,h.right,?_⟩
    obtain ⟨_,ma⟩ := h.rows.total e
    obtain ⟨_,nb⟩ := h.cols.total e
    obtain ⟨_,adj⟩ := adjoint_exists p (p.parallel_axis h.cols h.right (.inl rfl) nb)
    have ak := h.inverse p a ma nb adj
    intro x y u v mx ny
    obtain ⟨_,rt,g,_⟩ := pair_value p x y
    obtain ⟨_,at'⟩ := p.product (product_axes ak).1 rt
    have rk := p.associate (c at') ak (p.unit_right rt)
    have j := pair_move p h.rows h.cols h.left h.right ma nb adj mx ny g at' rk
    exact first_probes p x y u v ((probe_equal p g j).mpr rfl)
  · intro h
    refine ⟨parallel_under edges.reverse h.rows,parallel_under edges.reverse h.cols,h.left,h.right,?_⟩
    intro x y u v mx ny z
    refine (k x y z).trans (Iff.trans ?_ (k u v z).symm)
    exact exists_congr fun t => and_congr (h.labels mx ny t) Iff.rfl

theorem first_frame (d : Datum K e f o) :
    Frame (Projective.form (KernelEdges K) e true) e f o := by
  have frame := datum_frame d
  have pencil := pencil_data_iff.mpr d
  have obs := first_observations pencil
  have g := obs.incidence
  have site := pencil.change obs
  obtain ⟨u,ru,hit⟩ := frame.meeting
  refine ⟨(g.origin _).mp frame.origin,⟨u,(g.radial _ _).mp ru,(g _ _).mp hit⟩,
    fun x => (g _ _).symm.trans ((frame.reciprocity x).trans (g _ _)),
    (g.same _ _ _).mp frame.transverse,?_,?_,site.2.2.2,site.2.2.1,?_,?_⟩
  · intro _ _ r s h
    exact frame.distinguish _ _ ((g.radial _ _).mpr r) ((g.same _ _ _).mpr s)
      ((g.same _ _ _).mpr h)
  · intro x
    exact (frame.observe x).imp (g.same _ _ _).mp (fun ⟨_,r,t⟩ =>
      ⟨_,(g.radial _ _).mp r,(g _ _).mp t⟩)
  · intro x
    exact (g.radial _ _).symm.trans ((frame.orbit x).trans (or_congr (g.origin _)
      (exists_congr fun M => exists_congr fun N => and_congr (first_actions d M N) Iff.rfl)))
  · intro M N h
    exact (first_actions d N M).mp (frame.swap M N ((first_actions d M N).mpr h))

#print axioms first_actions
#print axioms first_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
