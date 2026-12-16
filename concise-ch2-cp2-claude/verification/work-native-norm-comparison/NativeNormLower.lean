import NativeNormRatio

/-! If x + d = k and the squared error is at most b, the parallelogram
    estimate bounds N(x) by 2b + 2N(k). Cancel 2b and the doubled unit
    to obtain a lower bound on N(k). -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop}
variable {e f o i x d k a b h l u r : X}

theorem norm_lower (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (sum : Plus Q e f x d k) (nx : NormGraph Q e f x a) (bd : Bound Q e f d b)
    (dbl : Plus Q e f b b h) (add : Plus Q e f h l a)
    (nk : NormGraph Q e f k u) (half : Plus Q e f r r l) : NormBelow Q e f r u := by
  have g := m.panel.moves
  have rd := ((m.panel.plus_iff _ _ _).mpr sum).2.1
  obtain ⟨_,opp⟩ := g.solve p.origin rd (PencilMoves.zero_axis p.origin)
  have sub := Direction.Gap.ungroup m.panel sum opp (g.plus_zero (norm_input nx) p.origin)
  have rb := ((m.panel.plus_iff _ _ _).mpr dbl).1
  obtain ⟨_,bu⟩ := g.sum_exists p.origin rb (norm_output nk)
  obtain ⟨_,both⟩ := g.sum_exists p.origin bu.1 bu.1
  obtain ⟨_,_,⟨_,cx,xx⟩,rep,gap⟩ := bound_sum m (bound_opp m bd ⟨_,p.origin,opp⟩)
    (bound_exact m nk) (g.commute p.origin sub) bu both
  obtain ⟨_,ca,na⟩ := nx
  obtain rfl := conjugate_unique p anc cx ca
  obtain rfl := p.incidence.rays.single xx na
  obtain ⟨_,two⟩ := g.sum_exists p.origin (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  have pos := pos_add m (pos_unit m) (pos_unit m) two
  have rr := ((m.panel.plus_iff _ _ _).mpr half).1
  obtain ⟨_,tr⟩ := p.product two.1 rr
  obtain ⟨_,tu⟩ := p.product two.1 (norm_output nk)
  have r2 := p.right_dist two (p.unit_left rr) (p.unit_left rr) tr
  have u2 := p.right_dist two (p.unit_left (norm_output nk)) (p.unit_left (norm_output nk)) tu
  obtain rfl := g.single p.origin r2 half
  have upper := Direction.Interpolation.crossed m.panel bu bu dbl u2 both
  apply (norm_mul_iff p (unit_central m.panel.drawing_comm)
    (norm_represented p anc (pos_rep m pos)) (pos_nonzero m pos) tr tu).mp
  exact (norm_add_iff p add upper).mp ⟨_,norm_represented p anc rep,gap⟩

#print axioms norm_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
