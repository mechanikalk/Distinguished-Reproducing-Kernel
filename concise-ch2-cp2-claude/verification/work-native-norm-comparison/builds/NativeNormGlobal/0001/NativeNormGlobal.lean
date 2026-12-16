import NativeNormScale

/-! The endpoint opposite k in the incidence table has reciprocal squared
    size. Thus a sample on either endpoint gives a two-sided scale test.
    The origin satisfies every positive upper bound directly. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop}
variable {e f o i x y k a b h l u v r s : X}

theorem norm_reciprocal_edge (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (nk : NormGraph Q e f k u) (live : ¬ Origin Q k) :
    ∃ y v, Q k y ∧ NormGraph Q e f y v ∧ Times Q e f u v e := by
  obtain ⟨_,ck,uk⟩ := nk
  have hk := (conjugate_iff p anc).mp ck
  obtain ⟨_,z,_,rz,_,hit⟩ := anc
  obtain ⟨y,ry,yj,_⟩ := p.divide_right hk.1 (hk.live p live) rz
  have edge := (hk.reverse p |>.at_unit p yj).mpr (p.symmetric hit)
  obtain ⟨v,ny⟩ := Basis.norm_axis m.panel ry
  have ne : NormGraph Q e f e e :=
    ⟨_,adjoint_conjugate p anc (adjoint_unit p),p.unit_left (.inl rfl)⟩
  have nz := opposite_norm m.panel ne
    ((anchor_edge p.incidence p.moves anc rz).mp (p.symmetric hit))
  exact ⟨_,_,edge,ny,Basis.norm_product m.panel
    ⟨_,adjoint_conjugate p anc (hk.reverse p),m.panel.drawing_comm uk⟩ ny nz
    (m.panel.drawing_comm yj)⟩

theorem norm_reverse_inverse (p : Spine Q e f o) (c : Abelian Q e f)
    (sx : SquareValue Q e f x) (sy : SquareValue Q e f y)
    (xu : Times Q e f x u e) (yv : Times Q e f y v e)
    (le : NormBelow Q e f u v) : NormBelow Q e f y x := by
  obtain ⟨_,yu⟩ := p.product (product_axes yv).1 (product_axes xu).2
  have step := norm_mul p (unit_central c) sy yu yv le
  exact norm_mul p (unit_central c) sx (p.inverse_undo xu (c yu))
    (p.unit_right (product_axes xu).1) step

theorem norm_move_double (p : Spine Q e f o) (xx : Plus Q e f x x a)
    (yy : Plus Q e f y y b) (ay : Times Q e f a y e) : Times Q e f x b e := by
  have add := p.incidence.projective_plus p.moves
  obtain ⟨_,xy⟩ := p.product ((add _ _ _).mpr xx).1 ((add _ _ _).mpr yy).1
  obtain ⟨_,xb⟩ := p.product ((add _ _ _).mpr xx).1 yy.1
  exact (Seed.moves p.incidence p.moves).single p.origin (p.left_dist yy xy xy xb)
    (p.right_dist xx xy xy ay) ▸ xb

theorem norm_global (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (t : Basis.Turning Q e f i) (cov : Basis.Coverage Q e i) (nk : NormGraph Q e f k u)
    (pr : Flow.Positive Q e r) (r2 : Plus Q e f r r h) (r4 : Plus Q e f h h a)
    (r8 : Plus Q e f a a b) : NormBelow Q e f u b ∨ NormBelow Q e f r u := by
  have ph := pos_add m pr pr r2
  have pa := pos_add m ph ph r4
  have pb := pos_add m pa pa r8
  rcases p.split (norm_input nk) with zero|live
  · exact .inl (norm_bound_le p anc nk (bound_zero m zero pb))
  obtain ⟨y,v,edge,ny,uv⟩ := norm_reciprocal_edge p anc m nk live
  rcases cov k y (norm_input nk) (norm_input ny) edge with vk|vy
  · exact norm_scale p anc m t vk nk pr r2 r4 r8
  obtain ⟨_,pq,bq⟩ := pos_div m pb (pos_unit m)
  have g := m.panel.moves
  obtain ⟨_,q2⟩ := g.sum_exists p.origin (pos_axis m pq) (pos_axis m pq)
  obtain ⟨_,q4⟩ := g.sum_exists p.origin q2.1 q2.1
  obtain ⟨_,q8⟩ := g.sum_exists p.origin q4.1 q4.1
  have rq := norm_move_double p r2 q8 (norm_move_double p r4 q4 (norm_move_double p r8 q2 bq))
  have su := norm_represented p anc ⟨_,nk⟩
  rcases norm_scale p anc m t vy ny pq q2 q4 q8 with small|large
  · exact .inr (norm_reverse_inverse p m.panel.drawing_comm su
      (norm_represented p anc (pos_rep m pr)) uv rq small)
  · exact .inl (norm_reverse_inverse p m.panel.drawing_comm
      (norm_represented p anc (pos_rep m pb)) su bq uv large)

#print axioms norm_reciprocal_edge
#print axioms norm_reverse_inverse
#print axioms norm_move_double
#print axioms norm_global
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
