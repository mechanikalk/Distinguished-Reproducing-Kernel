import NativeRayBook

/-! One unique source is equivalent to a generator and separation. Coverage
supplies a generator and locates every norm. With these cuts, separation
is equivalent to ruling out a scalar that admits no positive ratio bound. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x u b : X}

theorem one_source_iff_gen_separated (m : Mobile Q e f i) :
    OneSource Q e ↔ (∃ j, Generator Q e j) ∧ Continuity.Separated Q e f := by
  constructor
  · rintro ⟨_,src,unique⟩
    obtain ⟨j,gj,_⟩ := src.1
    exact ⟨⟨j,gj⟩,sight_separated m src.2.1 src.2.2 unique⟩
  rintro ⟨⟨j,gj⟩,sep⟩
  have turn := (generator_iff m).mp gj
  have h := still_common m gj
  refine ⟨_,h.1,j,h.2,?_⟩
  intro y hy
  exact unique_end (on_turn m turn) sep _ _ _
    ((run_intersection m turn).mp ⟨h.1,hy⟩) ((run_intersection m turn).mp h)

theorem one_source_iff_separated (m : Mobile Q e f i) (cov : Continuity.Cover Q e) :
    OneSource Q e ↔ Continuity.Separated Q e f :=
  (one_source_iff_gen_separated m).trans ⟨And.right,fun s => ⟨cover_generator m cov,s⟩⟩

theorem tested_joint_iff (r : ReturnsAt K e f o) (a : Equivalent Q (Links K))
    (cov : Continuity.Cover Q e) : JointSymmetry K e f ↔ TwinRepresentative Q e f := by
  have d := move_tests (links_tests r.datum) a.reverse
  have v : PencilMeasure Q e f o (Returned Q e f o) := .inl (fun _ _ _ => Iff.rfl)
  exact (orbit_external_symmetry r a).trans (twin_sight_cover d cov v).symm

theorem bound_of_norm_le (p : Spine Q e f o) (anc : Anchor Q e)
    (nx : NormGraph Q e f x u) (le : NormBelow Q e f u b) : Bound Q e f x b := by
  obtain ⟨_,⟨_,_,v,mul⟩,sum⟩ := le
  exact ⟨_,_,nx,⟨_,_,adjoint_conjugate p anc (v.reverse p),mul⟩,sum⟩

/-- A nonzero infinitesimal has an unbounded inverse. Conversely, a
positive lower cut on the norm of an inverse would bound the original
scalar. The conclusion supplies no choice of bounds. -/
theorem no_huge_iff_separated (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (loc : ∀ x, SquareValue Q e f x → Located Q e x) :
    (∀ x, Radial Q e x → ¬ ¬ Continuity.Finite Q e f x) ↔ Continuity.Separated Q e f := by
  have c : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  have ne : NormGraph Q e f e e :=
    ⟨_,adjoint_conjugate p anc (adjoint_unit p),p.unit_left (.inl rfl)⟩
  constructor
  · intro all x small
    obtain ⟨_,_,nx,_⟩ := small _ (pos_unit m)
    rcases p.split (norm_input nx) with z|nz
    · exact z
    obtain ⟨y,ry,_,_,yx,_⟩ := p.two_sided_inverse (norm_input nx) nz
    apply False.elim
    apply all y ry
    rintro ⟨_,pb,by'⟩
    obtain ⟨_,ph,h2⟩ := pos_half m (pos_unit m)
    obtain ⟨_,pr,br⟩ := pos_div m pb ph
    have eh := norm_bound_le p anc ne (bound_mul m by' (small _ pr) yx br)
    have he := norm_pos_step p anc m ph h2
    exact he.2 (norm_antisymm p ((norm_test p anc _ _).mp he.1) eh)
  intro sep x rx bad
  rcases p.split rx with z|nz
  · exact bad ⟨_,pos_unit m,bound_zero m z (pos_unit m)⟩
  obtain ⟨y,ry,ny',xy,_,_⟩ := p.two_sided_inverse rx nz
  obtain ⟨_,nx⟩ := Basis.norm_axis m.panel rx
  obtain ⟨_,ny⟩ := Basis.norm_axis m.panel ry
  have inv := Basis.norm_product m.panel nx ny ne xy
  apply ny'
  apply sep
  intro a pa
  obtain ⟨_,ph,h2⟩ := pos_half m pa
  rcases loc _ (norm_represented p anc ⟨_,ny⟩) _ _ _ ph ph
      ((m.panel.plus_iff _ _ _).mpr h2) with high|low
  · obtain ⟨_,pq,hq⟩ := pos_div m ph (pos_unit m)
    have le := norm_reverse_inverse p c (norm_represented p anc (pos_rep m pq))
      (norm_represented p anc ⟨_,nx⟩) (c hq) inv ((norm_test p anc _ _).mp high.1)
    exact False.elim (bad ⟨_,pq,bound_of_norm_le p anc nx le⟩)
  exact bound_of_norm_le p anc ny ((norm_test p anc _ _).mp low.1)

theorem one_source_iff_no_huge (d : DualTests Q e f o) (twin : TwinRepresentative Q e f)
    (cov : Continuity.Cover Q e) :
    OneSource Q e ↔ ∀ x, Radial Q e x → ¬ ¬ Continuity.Finite Q e f x :=
  (one_source_iff_separated (twin_mobile d twin) cov).trans
    (no_huge_iff_separated d.1.geometry.spine d.1.geometry.anchor (twin_mobile d twin)
      (norm_recover d twin cov).2.1.1).symm

theorem total_support_iff_no_huge :
    TotalSupport Q e f o ↔ DualTests Q e f o ∧ TwinRepresentative Q e f ∧
    Continuity.Cover Q e ∧ Continuity.Filled Q e ∧
    ∀ x, Radial Q e x → ¬ ¬ Continuity.Finite Q e f x := by
  apply total_support_iff.trans
  have v : PencilMeasure Q e f o (Returned Q e f o) := .inl (fun _ _ _ => Iff.rfl)
  constructor
  · rintro ⟨k,s,cov,fill,one⟩
    have d := sight_candidate.mp k
    have twin := (twin_sight_cover d cov v).mpr s
    exact ⟨d,twin,cov,fill,(one_source_iff_no_huge d twin cov).mp one⟩
  rintro ⟨d,twin,cov,fill,nh⟩
  exact ⟨sight_candidate.mpr d,(twin_sight_cover d cov v).mp twin,cov,fill,
    (one_source_iff_no_huge d twin cov).mpr nh⟩

#print axioms one_source_iff_gen_separated
#print axioms one_source_iff_separated
#print axioms tested_joint_iff
#print axioms bound_of_norm_le
#print axioms no_huge_iff_separated
#print axioms one_source_iff_no_huge
#print axioms total_support_iff_no_huge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
