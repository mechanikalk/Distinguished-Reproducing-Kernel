import RowsGraphAxis

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.RowsGraph
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction Generation OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial Grid Plus Times Origin)
open NativeIncidenceDiagram.PencilMoves (product_axis zero_axis)
open Probes (Entries)
open FrameBridge PhaseGrowth EventFrame
variable {F X : Type} [Fld F] {K : X → X → X → Prop} {P : X → X → Prop}
variable {e f o x y z : X} {a b c : F} {U V W Z : Pt F} {S : X → F → Prop}

theorem rows_graph_left (p : Spine P e f o) (s : rows_graph_axis P e f S)
    (x : X) : ∃ W, rows_graph_plane P e f S x W := by
  obtain ⟨u,v,g⟩ := p.cover x
  obtain ⟨i,si⟩ := (s.1 u).mp g.1
  obtain ⟨j,sj⟩ := (s.1 v).mp g.2.1
  exact ⟨(i,j),u,v,g,si,sj⟩

theorem rows_graph_right (p : Spine P e f o) (s : rows_graph_axis P e f S)
    (W : Pt F) : ∃ x, rows_graph_plane P e f S x W := by
  obtain ⟨u,su⟩ := s.2.1 W.1
  obtain ⟨v,sv⟩ := s.2.1 W.2
  obtain ⟨x,g⟩ := p.incidence.make p.moves ((s.1 u).mpr ⟨_,su⟩) ((s.1 v).mpr ⟨_,sv⟩)
  exact ⟨x,u,v,g,su,sv⟩

theorem rows_graph_marks (p : Spine P e f o) (s : rows_graph_axis P e f S) :
    rows_graph_plane P e f S e pe ∧ rows_graph_plane P e f S f pf ∧
    rows_graph_plane P e f S o po := by
  have z := rows_graph_zero p s
  have t := rows_graph_unit p s
  exact ⟨⟨_,_,p.row_zero (.inl rfl),t,z⟩,⟨_,_,p.incidence.mark p.origin,z,t⟩,
    ⟨_,_,p.row_zero (zero_axis p.origin),z,z⟩⟩

theorem rows_graph_rows (p : Spine P e f o) (s : rows_graph_axis P e f S)
    (dx : rows_graph_plane P e f S x U) (dy : rows_graph_plane P e f S y V) :
    SameRow P x y ↔ U=V := by
  obtain ⟨u,v,g,su,sv⟩ := dx
  obtain ⟨k,l,j,sk,sl⟩ := dy
  constructor
  · intro rows
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves g j rows
    exact pair_eq (rows_graph_single p s su sk) (rows_graph_single p s sv sl)
  rintro rfl
  obtain rfl := rows_graph_injective p s su sk
  obtain rfl := rows_graph_injective p s sv sl
  exact p.labels g j

theorem rows_graph_label (p : Spine P e f o) (s : rows_graph_axis P e f S)
    (x : X) (a : F) : rows_graph_plane P e f S x (a,𝟘) ↔ S x a := by
  constructor
  · rintro ⟨u,v,g,su,sv⟩
    have eq : v=o := rows_graph_injective p s sv (rows_graph_zero p s)
    subst v
    have ux : x=u := p.axis g.1 (p.labels g (p.row_zero g.1))
    exact ux.symm ▸ su
  intro sx
  exact ⟨_,_,p.row_zero ((s.1 x).mpr ⟨_,sx⟩),sx,rows_graph_zero p s⟩

/-- Pairing values in the point carrier are exactly the scalar images
    of the coordinate formula. No interpreter for the plane is supplied. -/
theorem rows_graph_pair (p : Spine P e f o) (s : rows_graph_axis P e f S)
    (dx : rows_graph_plane P e f S x U) (dy : rows_graph_plane P e f S y V)
    (z : X) : Projective.pairing P e x y z ↔ S z (h U V) := by
  obtain ⟨u,v,g,su,sv⟩ := dx
  obtain ⟨k,l,j,sk,sl⟩ := dy
  obtain ⟨i,di⟩ := adjoint_exists p j.1
  obtain ⟨t,dt⟩ := adjoint_exists p j.2.1
  obtain ⟨m,mi⟩ := p.product g.1 di.1
  obtain ⟨n,nt⟩ := p.product g.2.1 dt.1
  obtain ⟨w,plus⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis mi) (product_axis nt)
  have value := pair_grid p g j di dt mi nt plus
  have si := (rows_graph_arithmetic p s sk sk i).2.2.mp di
  have st := (rows_graph_arithmetic p s sl sl t).2.2.mp dt
  have sm := (rows_graph_arithmetic p s su si m).2.1.mp mi
  have sn := (rows_graph_arithmetic p s sv st n).2.1.mp nt
  have sw : S w (h U V) := (rows_graph_arithmetic p s sm sn w).1.mp plus
  exact ⟨fun v => pair_unique p value v ▸ sw,fun sz => rows_graph_injective p s sw sz ▸ value⟩

theorem rows_graph_edge (p : Spine P e f o) (anc : Anchor P e) (s : rows_graph_axis P e f S)
    (dx : rows_graph_plane P e f S x U) (dy : rows_graph_plane P e f S y V) :
    P x y ↔ Q U V := by
  obtain ⟨z,rz,v,_⟩ := pair_value p x y
  have sz := (rows_graph_pair p s dx dy z).mp v
  have add := (rows_graph_arithmetic p s (rows_graph_unit p s) sz o).1
  refine (pair_hit p v).trans ((anchor_edge p.incidence p.moves anc rz).trans ?_)
  constructor
  · rintro ⟨w,ow,t⟩
    obtain rfl := p.pin ow
    exact neg_unique (rows_graph_single p s (add.mp t) (rows_graph_zero p s))
  intro q
  refine ⟨o,p.origin,add.mpr ?_⟩
  unfold Q at q
  rw [q,addN]
  exact rows_graph_zero p s

/-- Incidence transport to the links of the actual compact table. -/
theorem rows_graph_bridge (r : ReturnsAt K e f o) (s : rows_graph_axis (Links K) e f S) :
    Bridge (Links K) (Links (Entries (compactPoint (F:=F)))) (rows_graph_plane (Links K) e f S) :=
  ⟨rows_graph_left r.spine s,rows_graph_right r.spine s,fun dx dy =>
    (rows_graph_edge r.spine (links_tests r.datum).1.geometry.anchor s dx dy).trans
      ((ReflectionExamples.model_frame F).2 _ _)⟩

#print axioms rows_graph_left
#print axioms rows_graph_right
#print axioms rows_graph_marks
#print axioms rows_graph_rows
#print axioms rows_graph_label
#print axioms rows_graph_pair
#print axioms rows_graph_edge
#print axioms rows_graph_bridge
end Concise.FieldModel.RowsGraph
