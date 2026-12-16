import CycleMotion


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

/-- The right slot acts by the adjoint scalar. The left slot and right
    slot therefore cancel whenever the two scalar labels sum to zero. -/
theorem scalar_skew (p : Spine Q e f o) (ab : Abelian Q e f)
    (adj : Adjoint Q e f x y) (zero : Plus Q e f x y o)
    (sa : ProjectiveScale Q e x a b) (sc : ProjectiveScale Q e x c d)
    (bc : Projective.pairing Q e b c u) (ad : Projective.pairing Q e a d v) :
    Plus Q e f u v o := by
  obtain ⟨t,_,ac,_⟩ := pair_value p a c
  obtain ⟨s,_,ca,_⟩ := pair_value p c a
  obtain ⟨_,xt⟩ := p.product adj.radial ac.1
  obtain ⟨_,xs⟩ := p.product adj.radial ca.1
  obtain ⟨_,yt⟩ := p.product adj.1 ac.1
  have da := scale_pairing_left p sc ca xs
  have right := adj.product p (pair_hermitian p ca ac) xs (ab yt)
  obtain rfl := pair_unique p bc (scale_pairing_left p sa ac xt)
  obtain rfl := adjoint_unique p (pair_hermitian p da ad) right
  exact p.right_dist zero xt yt (p.times_zero_left ac.1)

/-- A radial quarter turn gives a skew-adjoint scalar operator on all points. -/
theorem phase_skew (law : ReturnsAt K e f o) (phase : PhaseImage (Links K) e x)
    (sa : ProjectiveScale (Links K) e x a b) (sc : ProjectiveScale (Links K) e x c d)
    (bc : Projective.pairing (Links K) e b c u) (ad : Projective.pairing (Links K) e a d v) :
    Plus (Links K) e f u v o := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  obtain ⟨_,adj,_,zero⟩ := (phase_image_iff p anc).mp phase
  exact scalar_skew p ab adj zero sa sc bc ad

/-- Recover the phase by testing skew-adjointness at the unit axis.
    Unit length is expressed by the same projective pairing. -/
theorem phase_skew_iff (law : ReturnsAt K e f o) :
    let Q := Links K
    PhaseImage Q e x ↔ Radial Q e x ∧ Projective.pairing Q e x x e ∧
      ∀ a b c d u v, ProjectiveScale Q e x a b → ProjectiveScale Q e x c d →
        Projective.pairing Q e b c u → Projective.pairing Q e a d v → Plus Q e f u v o := by
  intro Q
  obtain ⟨p,anc,_,_⟩ := Release.geometry law
  constructor
  · intro phase
    obtain ⟨_,adj,mul,_⟩ := (phase_image_iff p anc).mp phase
    exact ⟨adj.radial,line_pair p adj.radial adj mul,fun _ _ _ _ _ _ => phase_skew law phase⟩
  rintro ⟨rx,norm,skew⟩
  obtain ⟨y,adj⟩ := adjoint_exists p rx
  obtain ⟨_,xy⟩ := p.product rx adj.1
  have eq := pair_unique p (line_pair p rx adj xy) norm
  obtain ⟨_,g,ge⟩ := p.moves.dilations x rx
  have ex : ProjectiveScale Q e x e x := ⟨rx,_,x,g,ge,ge,fun _ => Iff.rfl⟩
  have xe := line_pair p rx (adjoint_unit p) (p.unit_right rx)
  have ey := line_pair p (.inl rfl) adj (p.unit_left adj.1)
  exact (phase_image_iff p anc).mpr ⟨y,adj,eq ▸ xy,skew e x e x x y ex ex xe ey⟩

/-- Total scalar action, whole-table invariance and skew-adjointness recover
    the phase. The unit norm follows by comparing the two diagonal readings. -/
theorem phase_operator_iff (law : ReturnsAt K e f o) :
    let Q := Links K
    PhaseImage Q e x ↔ (∀ a, ∃ b, ProjectiveScale Q e x a b) ∧
      (∀ a b c d t, ProjectiveScale Q e x a b → ProjectiveScale Q e x c d →
        (K a c t ↔ K b d t)) ∧
      ∀ a b c d u v, ProjectiveScale Q e x a b → ProjectiveScale Q e x c d →
        Projective.pairing Q e b c u → Projective.pairing Q e a d v → Plus Q e f u v o := by
  intro Q
  obtain ⟨p,anc,_,_⟩ := Release.geometry law
  constructor
  · intro phase
    obtain ⟨_,adj,mul,zero⟩ := (phase_image_iff p anc).mp phase
    obtain ⟨total,_,keep⟩ := reproduces law adj mul zero
    exact ⟨total,keep,fun _ _ _ _ _ _ => phase_skew law phase⟩
  rintro ⟨total,keep,skew⟩
  obtain ⟨_,sc⟩ := total e
  have rx := sc.1
  obtain ⟨_,g,ge⟩ := p.moves.dilations x rx
  have ex : ProjectiveScale Q e x e x := ⟨rx,_,x,g,ge,ge,fun _ => Iff.rfl⟩
  obtain ⟨a,_,ke,_⟩ := Release.rises law e
  have kx := (keep e x e x a ex ex).mp ke
  obtain ⟨xe,xe'⟩ := (Range.same_radius law kx ke).mpr rfl
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  have ee := line_pair p (.inl rfl) (adjoint_unit p) (p.unit_left (.inl rfl))
  have eq := norm_antisymm p ((Range.radius_iff law xx ee).mp xe) ((Range.radius_iff law ee xx).mp xe')
  exact (phase_skew_iff law).mpr ⟨rx,eq ▸ xx,skew⟩

#print axioms scalar_skew
#print axioms phase_skew
#print axioms phase_skew_iff
#print axioms phase_operator_iff

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
