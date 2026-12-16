import NativeRayBase

/-! Realize the compact reading from the origin as a spread and overlap
of two directions. A perpendicular displacement of squared norm n
changes the diagonal from the unit to 1 + n and leaves both cross
pairings equal to the unit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop} {e f o x s t n : X}

theorem ray_from_norm (p : Spine Q e f o) (anc : Anchor Q e) (c : Abelian Q e f)
    (sq : SquareValue Q e f n) (nt : Times Q e f n t s) (sum : Plus Q e f t s e) :
    ∃ y, RayReading Q e e y s t := by
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  have ee := p.unit_pair one
  obtain ⟨w,ww,ew⟩ := perpendicular_square p anc e sq
  obtain ⟨y,step⟩ := sum_full p e w
  obtain ⟨_,den⟩ := m.sum_exists p.origin one ww.1
  have yy := projection_pythagoras p step ee ww ew den
  have ey := add_second p step ee ew (m.plus_zero one p.origin)
  have ye := add_first p step ee (square_zero_flip p ew) (m.plus_zero one p.origin)
  have rt := (product_axes nt).2
  obtain ⟨_,mul⟩ := p.product rt den.1
  have eq := m.single p.origin (p.left_dist den (p.unit_right rt) (c nt) mul) sum
  have td := eq ▸ mul
  have live := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr td) p.unit).2
  exact ⟨y,(ray_balance p ee yy ey ye (p.unit_left den.1) (p.unit_left one)).mpr ⟨live,td,sum⟩⟩

theorem ray_from_compact (p : Spine Q e f o) (anc : Anchor Q e) (c : Abelian Q e f)
    (g : Projective.metric Q e true o x s t) : ∃ y, RayReading Q e e y s t := by
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  have mul := (compact_ratio p anc (unit_central c) xx g).2.2
  exact ray_from_norm p anc c (diagonal_square p anc xx) mul (norm_compact p anc c g).2.2

#print axioms ray_from_norm
#print axioms ray_from_compact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
