import NativeIntrinsicBitsEntry

/-! Every positive generated power is an orbit source on the original incidence.
Exact return detects the third successor. In particular the first power gives
a source that fails exact return on every plane satisfying the dual tests. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus)
open Projective (Mark)

variable {X : Type} {K L : X → X → X → Prop} {Q P : X → X → Prop}
variable {e f o x y u v h j : X}
variable {M N D : X → X → Prop}

theorem SurveyInput.power_links (g : SurveyInput Q K e f o) : Equivalent Q (Links K) := by
  have edges := g.near.edges
  exact fun a b => ⟨fun k => .inl ((edges a b).mp k),
    fun k => k.elim (edges a b).mpr (fun l => g.symmetric ((edges b a).mpr l))⟩

theorem power_index_along (d : DualTests Q e f o) (eq : Equivalent Q P) (j : X) :
    Agree (AtIndex Q e f o j) (AtIndex P e f o j) := by
  have a := d.1.geometry
  have d' := move_tests d eq
  have b := d'.1.geometry
  have s := shear_arithmetic a.spine a.anchor ((dilation_abelian a.spine a.anchor).mp d.2)
  have t := shear_arithmetic b.spine b.anchor ((dilation_abelian b.spine b.anchor).mp d'.2)
  intro x y z
  exact exists_congr fun w => and_congr
    ((row_factor a.spine a.anchor x y w).trans
      ((eq.form e true x y w).trans (row_factor b.spine b.anchor x y w).symm))
    ((s.powers w j z).trans ((eq.exponent e w j z).trans (t.powers w j z).symm))

theorem SurveyInput.on_links (g : SurveyInput Q K e f o) : SurveyInput (Links K) K e f o := by
  obtain ⟨d,j,⟨i,mark,inc⟩,atJ⟩ := survey_index.mp g
  have eq := g.power_links
  exact survey_index.mpr ⟨move_tests d eq,j,
    ⟨i,(eq.mark _ _).mp mark,(eq.plus _ _ _ _).mp inc⟩,fun x y z =>
      (atJ x y z).trans (power_index_along d eq j x y z)⟩

theorem SurveyInput.power_single (g : SurveyInput Q K e f o) :
    ∀ a b u v, K a b u → K a b v → u=v := by
  obtain ⟨d,j,⟨i,mark,inc⟩,atJ⟩ := survey_index.mp g
  have p := g.near.spine
  have a := g.near.anchor
  have ar := shear_arithmetic p a g.near.abelian
  intro x y u v l r
  obtain ⟨w,rw,_,only⟩ := form_value p true x y
  obtain ⟨b,f1,u1⟩ := (atJ x y u).mp l
  obtain ⟨c,f2,v1⟩ := (atJ x y v).mp r
  obtain rfl := only b ((row_factor p a x y b).mp f1)
  obtain rfl := only c ((row_factor p a x y c).mp f2)
  obtain ⟨_,_,_,one⟩ := ar.iterate rw (mark.step inc)
  exact (one u u1).trans (one v v1).symm

theorem power_line_along (eq : Equivalent Q P) (m : LineMotion Q D) : LineMotion P D :=
  ⟨m.1,m.2.1,fun h k => (aligned_change eq k _).symm.trans
    ((m.2.2 h k).trans (aligned_change eq k _))⟩

/-- The paired motions of the returning table also preserve each power table. -/
theorem SurveyInput.power_pair (g : SurveyInput (Links K) K e f o)
    (r : ReturnsAt L e f o) (eq : Equivalent (Links K) (Links L))
    (m : LinkedPair L M N) : LinkedPair K M N := by
  have d := r.datum
  have a := (pencil_data_iff.mpr d).motion
  have b : Equivalent (KernelEdges L) (Links K) :=
    fun x y => (datum_links d x y).symm.trans (eq x y).symm
  refine ⟨power_line_along eq.reverse m.1,power_line_along eq.reverse m.2.1,?_⟩
  intro x y u v xu yv z
  exact ⟨g.near.2.2.1 _ _ _ _ (probes_under b (motion_probes a ((total_action d).mp m) xu yv)) z,
    g.near.2.2.1 _ _ _ _ (probes_under b (motion_probes a ((total_action d).mp m.swap) yv xu)) z⟩

theorem SurveyInput.power_axis (g : SurveyInput (Links K) K e f o) : AxisOrbit K e o := by
  have p := g.near.spine
  obtain ⟨r,eq⟩ := tests_return g.near.tests
  constructor
  · intro x h
    rcases r.1.2.2.1.1 x ((aligned_change eq e x).mp h) with same|⟨_,_,m,k⟩
    · exact .inl same
    exact .inr ⟨_,_,g.power_pair r eq m,k⟩
  intro x y a b
  have rx := (p.aligned_axis x).mp (Partner.aligned a)
  exact (p.pencil rx (Partner.live a p.unit) y).mpr ((p.aligned_axis y).mp (Partner.aligned b))

theorem SurveyInput.power_frame (g : SurveyInput (Links K) K e f o) :
    ProbeFrame K e f o ∧ Trial K e f o ∧ OrbitSeparated K e := by
  have p := g.near.spine
  have axis := g.power_axis
  obtain ⟨_,_,_,_,_,hit⟩ := g.near.anchor
  have contrast : Contrast K := ⟨⟨_,_,hit⟩,fun all => p.origin o (all o o)⟩
  have orient : Orient K e := by
    intro x
    obtain ⟨D,y,m,_,xy,ry,_⟩ := g.2.2.2.2.2.1 x
    exact ⟨y,⟨D,m,xy⟩,y,ry,fun _ => Iff.rfl⟩
  have raw : RawOrient K e := by
    intro x
    obtain ⟨y,⟨D,m,xy⟩,r⟩ := orient x
    exact ⟨y,D,((g.symmetries D).mp m).coupled,xy,r⟩
  obtain ⟨D,s,ef,fe⟩ := probe_exchange p
  have swap : Coupled K D := s.coupled
  refine ⟨⟨contrast,axis.1,raw,D,swap,ef,fe⟩,⟨g.near.unit_row,p.origin,axis,orient,
    D,(g.symmetries D).mpr s,ef,fe,fun _ _ _ _ _ => swap.stable⟩,?_⟩
  intro x y u v close
  apply (axis.2 x y u v).resolve_right
  intro no
  exact Partner.live u p.unit (fun z h => close (fun eq => no ⟨z,h,eq ▸ h⟩))

theorem SurveyInput.power_variation (g : SurveyInput (Links K) K e f o) :
    Transport K (Variation K e f) := by
  have row {x y : X} (h : Variation K e f x y) : SameRow (Links K) x y := by
    rcases h with r|⟨a,b⟩
    · obtain rfl := r.unique g.power_single
      exact fun _ => Iff.rfl
    exact g.near.spine.separate a b
  exact ⟨fun x => ⟨_,variation_self K e f x⟩,fun x => ⟨_,variation_self K e f x⟩,
    fun l r => g.near.2.2.1 _ _ _ _ (total_probe_rows links_swap (row l) (row r))⟩

theorem SurveyInput.orbit_source (g : SurveyInput Q K e f o) : OrbitSource K e f o := by
  have v := g.on_links
  have p := v.near.spine
  obtain ⟨frame,trial,sep⟩ := v.power_frame
  have sat := saturated_restore (L:=RawPath K e f o (K e e)) v.power_variation
    (fun _ _ _ _ => path_rows e f o (K e e))
  refine ⟨frame,sep,p.thin,K e e,?_⟩
  exact fun x y z => (v.diagonal_closed.1.2.2.2 x y z).trans
    (((path_evolve p trial (K e e) x y z).symm).trans (sat x y z).symm)

theorem power_source (d : DualTests Q e f o) (m : SuccessorPoint Q e j) :
    OrbitSource (AtIndex Q e f o j) e f o ∧ Equivalent Q (Links (AtIndex Q e f o j)) :=
  ⟨(at_index d m).orbit_source,(at_index d m).power_links⟩

theorem power_return_iff (d : DualTests Q e f o) (m : SuccessorPoint Q e j)
    (two : Plus Q e f e e h) : ReturnsAt (AtIndex Q e f o j) e f o ↔ Plus Q e f h e j := by
  have g := at_index d m
  refine Iff.trans ?_ (degree_selection g two m (fun _ _ _ => Iff.rfl))
  exact ⟨fun r => g.near.return_of_datum r.datum,fun r => datum_returns_at (g.near.datum r)⟩

theorem first_power_source (d : DualTests Q e f o) :
    let K := AtIndex Q e f o e
    OrbitSource K e f o ∧ Equivalent Q (Links K) ∧ ¬ ReturnsAt K e f o := by
  have p := d.1.geometry.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have first : SuccessorPoint Q e e := ⟨o,Mark.zero p.origin,
    (p.incidence.projective_plus p.moves _ _ _).mpr (ops.commute p.origin (ops.plus_zero re p.origin))⟩
  obtain ⟨_,two⟩ := ops.sum_exists p.origin re re
  obtain ⟨s,eq⟩ := power_source d first
  refine ⟨s,eq,fun r => ?_⟩
  have three := (power_return_iff d first two).mp r
  exact successor_factor_ne_unit p d.1.geometry.anchor (second_point p two) three
    (depth_unit p) (p.unit_left re)

#print axioms SurveyInput.power_links
#print axioms power_index_along
#print axioms SurveyInput.on_links
#print axioms SurveyInput.power_single
#print axioms power_line_along
#print axioms SurveyInput.power_pair
#print axioms SurveyInput.power_axis
#print axioms SurveyInput.power_frame
#print axioms SurveyInput.power_variation
#print axioms SurveyInput.orbit_source
#print axioms power_source
#print axioms power_return_iff
#print axioms first_power_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
