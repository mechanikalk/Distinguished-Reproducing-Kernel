import thermal.ReturnCeiling
/-! A report on either end of each reciprocal edge rules out a scalar
    beyond all marks. Only individual samples are used, with no choice
    of an infinite sequence of points. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open ContactsTest Fibres MotionTest

variable {X : Type} {Q U : X → X → Prop} {K : X → X → X → Prop}
variable {e f o i x k u r h a b t : X}

/-- The scale estimate of norm_scale only needs the sample at one
    marked position. A script need not supply a live graph. -/
theorem sample_scale (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (turn : Basis.Turning Q e f i) (prg : Flow.Printed Q e i U)
    (samples : Readings.Samples Q e U) (lim : Flow.End Q e U k) (nk : NormGraph Q e f k u)
    (pr : Flow.Positive Q e r) (r2 : Plus Q e f r r h) (r4 : Plus Q e f h h a)
    (r8 : Plus Q e f a a b) : NormBelow Q e f u b ∨ NormBelow Q e f r u := by
  have j := m.panel.moves
  obtain ⟨_,r3⟩ := j.sum_exists p.origin r2.1 (pos_axis m pr)
  have p3 := pos_add m (pos_add m pr pr r2) pr r3
  obtain ⟨_,pv,v2⟩ := pos_half m pr
  obtain ⟨n,mn,test⟩ := take_sample m (at_end lim pv)
  obtain ⟨s,us⟩ := samples n mn
  obtain ⟨_,_,_,_,read⟩ := prg
  obtain ⟨_,_,v⟩ := (read n s).mp us
  have hs := site_iff_expr.mpr ⟨_,v⟩
  obtain ⟨_,add,bd⟩ := (ball_iff m (finite_axis (site_finite m turn hs)) pv).mp
    (ball_reverse m pv (test s us))
  obtain ⟨_,ns,pa⟩ := ratio_pair_norm m turn (site_ratio_pair m turn hs)
  rcases norm_ratio_cut m ns pa p3 with bs|⟨_,pg,gap⟩
  · have end4 := Direction.Gap.ungroup m.panel r3 r2 r4
    exact .inl (norm_bound_le p anc nk
      (bound_sum m bs (norm_double_bound m bd pv v2) add end4 r8))
  obtain ⟨_,pw,ww⟩ := pos_half m pg
  obtain ⟨_,rw⟩ := j.sum_exists p.origin (pos_axis m pr) (pos_axis m pw)
  obtain ⟨_,hg⟩ := j.sum_exists p.origin r2.1 (pos_axis m pg)
  have half := Direction.Interpolation.crossed m.panel r2 ww rw rw hg
  have ag := add_chain p (j.commute p.origin r3) hg gap
  exact .inr (norm_trans p anc ⟨_,norm_represented p anc (pos_rep m pw),rw⟩
    (norm_lower p anc m add ns bd v2 ag nk half))

/-- If x cannot have a finite bound, its reported reciprocal neighbour
    must fit every positive bound, violating separation at the origin. -/
theorem finite_of_reports (d : DualTests Q e f o) (m : Mobile Q e f i)
    (sep : Continuity.Separated Q e f) (rx : Radial Q e x)
    (see : ∀ y, Radial Q e y → Q x y →
      ∃ j V, Generator Q e j ∧ Flow.Printed Q e j V ∧ Flow.FastGraph Q e V ∧
        (Intersects Q e V x ∨ Intersects Q e V y)) :
    ¬ ¬ Continuity.Finite Q e f x := by
  intro bad
  have p := d.1.geometry.spine
  have anc := d.1.geometry.anchor
  rcases p.split rx with z|nz
  · exact bad ⟨_,pos_unit m,bound_zero m z (pos_unit m)⟩
  obtain ⟨_,nx⟩ := Basis.norm_axis m.panel rx
  obtain ⟨y,_,edge,ny,inv⟩ := norm_reciprocal_edge p anc m nx nz
  obtain ⟨j,V,gj,prg,fast,hit⟩ := see y (norm_input ny) edge
  have turn := (generator_iff m).mp gj
  have basic : Basis.Basic Q e f j :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean p anc),turn.turn⟩
  have samples := Readings.printed_samples basic prg
  have mt := on_turn m turn
  rcases hit with hx|hy
  · exact bad (param_finite mt turn (.inl ⟨prg,fast,Common.script_end m samples fast hx⟩) samples)
  have lim := Common.script_end m samples fast hy
  apply (fun zero : Origin Q y => zero x (p.symmetric edge))
  apply sep
  intro a pa
  obtain ⟨_,p4,r8⟩ := pos_half m pa
  obtain ⟨_,p2,r4⟩ := pos_half m p4
  obtain ⟨_,pr,r2⟩ := pos_half m p2
  rcases sample_scale p anc mt turn prg samples lim ny pr r2 r4 r8 with small|large
  · exact bound_of_norm_le p anc ny small
  obtain ⟨_,pq,rq⟩ := pos_div m pr (pos_unit m)
  have c : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  have le := norm_reverse_inverse p c (norm_represented p anc (pos_rep m pq))
    (norm_represented p anc ⟨_,nx⟩) (c rq) inv large
  exact False.elim (bad ⟨_,pq,bound_of_norm_le p anc nx le⟩)

/-- A positive rational bound may always be replaced by its numerator. -/
theorem numerator_bound (d : DualTests Q e f o)
    (pt : Flow.Positive Q e t) (xt : NormBelow Q e f x t) :
    ∃ n, Mark Q e n ∧ NormBelow Q e f x n := by
  have p := d.1.geometry.spine
  have anc := d.1.geometry.anchor
  have ab : Abelian Q e f := dilation_order p anc d.2
  obtain ⟨v,a,⟨mv,nv⟩,⟨ma,_⟩,mul⟩ := pt
  rcases Seed.mark_cases mv with z|⟨u,mu,step⟩
  · exact (nv z).elim
  have ev : NormBelow Q e f e v := ⟨u,Growth.nonnegative p anc mu,
    (Seed.moves p.incidence p.moves).commute p.origin
      ((p.incidence.projective_plus p.moves _ _ _).mp step)⟩
  have vt := (p.incidence.projective_times p.moves _ _ _).mp mul
  have st := square_remove p (unit_central ab) (Growth.nonnegative p anc mv) nv vt
    (Growth.nonnegative p anc ma)
  have ta := norm_mul p (unit_central ab) st (p.unit_right (product_axes vt).2) (ab vt) ev
  exact ⟨a,ma,norm_trans p anc xt ta⟩

/-- Ordinary coverage and separation on flags give the same bound
    without requiring a comparison table or a return law. -/
theorem bound_mark_cover (d : DualTests Q e f o)
    (cov : Continuity.Cover (FlagPlane Q e f) (east d.1.geometry.spine))
    (sep : Continuity.Separated (FlagPlane Q e f)
      (east d.1.geometry.spine) (north d.1.geometry.spine))
    (sx : SquareValue Q e f x) :
    ¬ ¬ ∃ n, Mark Q e n ∧ NormBelow Q e f x n := by
  have ft := flag_tests d
  have m := twin_mobile ft (flag_twin d)
  have nn := (no_huge_iff_separated ft.1.geometry.spine ft.1.geometry.anchor m
    (norm_recover ft (flag_twin d) cov).2.1.1).mpr sep
  obtain ⟨w,rw,get⟩ := OrbitTest.cone_witness d sx
  intro bad
  apply nn w rw
  intro b
  obtain ⟨_,pt,xt⟩ := get b
  exact bad (numerator_bound d pt xt)

/-- The report clause alone suffices once the table returns. -/
theorem bound_mark_reports (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (sx : SquareValue (Links K) e f x) :
    ¬ ¬ ∃ n, Mark (Links K) e n ∧ NormBelow (Links K) e f x n := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp (Repeat.regular r h))
  have ft := flag_tests d
  have m := twin_mobile ft (flag_twin d)
  have ax := (flag_lift p).radial_iff (k:=east p) (.inl rfl)
  obtain ⟨w,rw,get⟩ := OrbitTest.cone_witness d sx
  intro bad
  refine finite_of_reports ft m sep rw ?_ (fun b => ?_)
  · intro y ry edge
    obtain ⟨U,z,sc,hit,rz,view⟩ := Binary.observe_axis r h w.point ((ax w).mp rw)
      (fun eq => p.origin y.point (eq ▸ (show Links K w.point y.point from edge)))
    obtain ⟨⟨j,gj,prg⟩,fast,iff⟩ := Driven.script_lift d sc
    refine ⟨j,_,gj,prg,fast,?_⟩
    rcases view with eq|zw
    · exact .inl ((iff w).mpr (eq ▸ hit))
    have eq := print_neighbour p rz ((ax y).mp ry) zw (p.symmetric edge)
    exact .inr ((iff y).mpr (eq ▸ hit))
  obtain ⟨_,pt,xt⟩ := get b
  exact bad (numerator_bound d pt xt)

theorem bound_mark (law : Repeat.Law K e f o) (sx : SquareValue (Links K) e f x) :
    ¬ ¬ ∃ n, Mark (Links K) e n ∧ NormBelow (Links K) e f x n := by
  obtain ⟨r,h,_⟩ := (Repeat.criterion K).mp law
  exact bound_mark_reports r h sx

#print axioms sample_scale
#print axioms finite_of_reports
#print axioms numerator_bound
#print axioms bound_mark_cover
#print axioms bound_mark_reports
#print axioms bound_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
