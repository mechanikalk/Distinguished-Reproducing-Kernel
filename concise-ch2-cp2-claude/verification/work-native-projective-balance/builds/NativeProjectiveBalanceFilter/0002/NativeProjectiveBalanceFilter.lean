import NativeProjectiveBalanceLocal

/-! A label restriction retains an incidence exactly when it keeps the
origin and unit labels. Every paired action of any table with those same
incidences preserves the full datum. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Generation
variable {X : Type} {K L : X → X → X → Prop} {B : X → Prop}
variable {e f o x y : X} {M N S : X → X → Prop}

def Filtered (K : X → X → X → Prop) (B : X → Prop) (x y z : X) :=
  K x y z ∧ B z

theorem filter_transport (B : X → Prop) (t : Transport K S) : Transport (Filtered K B) S :=
  ⟨t.1,t.2.1,fun sx sy z => and_congr (t.2.2 sx sy z) Iff.rfl⟩

variable (d : Datum K e f o)
include d

theorem lift_action (g : Equivalent (KernelEdges K) (KernelEdges L)) (j : Action L o M N) :
    Action K o M N := by
  have full := pencil_data_iff.mpr d
  have p := spine_under g d.spine
  have center := central_under g ((central_iff d.spine).mpr full.comm)
  obtain ⟨_,ma⟩ := j.rows.total e
  obtain ⟨_,nb⟩ := j.cols.total e
  obtain ⟨_,adj⟩ := adjoint_exists p (p.parallel_axis j.cols j.right (.inl rfl) nb)
  have ak := j.inverse p (anchor_under g d.anchor) ma nb adj
  refine ⟨parallel_under g.reverse j.rows,parallel_under g.reverse j.cols,j.left,j.right,?_⟩
  intro x y u v mx ny
  obtain ⟨_,rt,xy,_⟩ := pair_value p x y
  obtain ⟨_,at'⟩ := p.product (product_axes ak).1 rt
  have rk := p.associate ((central_iff p).mp center at') ak (p.unit_right rt)
  have uv := pair_move p j.rows j.cols j.left j.right ma nb adj mx ny xy at' rk
  exact full.2.1 x y u v (probes_under g.reverse ((probe_equal p xy uv).mpr rfl))

theorem filter_rows (he : B e) (x z : X) :
    ConstantRow K x z ↔ ConstantRow (Filtered K B) x z :=
  ⟨fun h y => ⟨h y,((datum_sound d).constant z h).2.symm ▸ he⟩,fun h y => (h y).1⟩

theorem filter_hit (B : X → Prop) (x y : X) :
    KernelEdges (Filtered K B) x y ↔ KernelEdges K x y ∧ B o ∧ B e := by
  constructor
  · rintro ⟨z,w,⟨k,hz⟩,r⟩
    have row : ConstantRow K z w := fun t => (r t).1
    obtain ⟨rfl,rfl⟩ := (datum_sound d).constant w row
    exact ⟨⟨_,_,k,row⟩,hz,(r x).2⟩
  · rintro ⟨⟨z,w,k,r⟩,ho,he⟩
    exact ⟨_,_,⟨k,((datum_sound d).constant w r).1.symm ▸ ho⟩,(filter_rows d he z w).mp r⟩

theorem filter_edges (ho : B o) (he : B e) :
    Equivalent (KernelEdges K) (KernelEdges (Filtered K B)) :=
  fun x y => ⟨fun h => (filter_hit d B x y).mpr ⟨h,ho,he⟩,
    fun h => ((filter_hit d B x y).mp h).1⟩

theorem filter_edges_iff (B : X → Prop) :
    Equivalent (KernelEdges K) (KernelEdges (Filtered K B)) ↔ B o ∧ B e := by
  obtain ⟨x,_,h⟩ := (datum_frame d).meeting
  exact ⟨fun g => ((filter_hit d B x e).mp ((g _ _).mp h)).2,fun h => filter_edges d h.1 h.2⟩

theorem filter_actions (ho : B o) (he : B e) (M N : X → X → Prop) :
    Action K o M N ↔ Action (Filtered K B) o M N := by
  have g := filter_edges d ho he
  exact ⟨fun h => ⟨parallel_under g h.rows,parallel_under g h.cols,h.left,h.right,
    fun mx ny z => and_congr (h.labels mx ny z) Iff.rfl⟩,lift_action d g⟩

theorem filter_frame (ho : B o) (he : B e) : Frame (Filtered K B) e f o := by
  have g := filter_edges d ho he
  have frame := datum_frame d
  have site := site_under g (fun _ => filter_transport B) d.1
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
      (exists_congr fun M => exists_congr fun N => and_congr (filter_actions d ho he M N) Iff.rfl)))
  · intro M N h
    exact (filter_actions d ho he N M).mp (frame.swap M N ((filter_actions d ho he M N).mpr h))

theorem filter_frame_iff (B : X → Prop) : Frame (Filtered K B) e f o ↔ B o ∧ B e := by
  refine ⟨?_,fun h => filter_frame d h.1 h.2⟩
  intro h
  obtain ⟨x,_,hit⟩ := h.meeting
  exact ((filter_hit d B x e).mp hit).2

#print axioms Filtered
#print axioms filter_transport
#print axioms lift_action
#print axioms filter_rows
#print axioms filter_hit
#print axioms filter_edges
#print axioms filter_edges_iff
#print axioms filter_actions
#print axioms filter_frame
#print axioms filter_frame_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
