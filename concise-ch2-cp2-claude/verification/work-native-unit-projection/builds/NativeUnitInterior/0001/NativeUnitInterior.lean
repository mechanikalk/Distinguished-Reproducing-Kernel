import NativePairedBook

/-! A point lies strictly inside when a distinct unit row projects onto its own row along its ray. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b c r z w k n : X}

def UnitInterior (Q : X → X → Prop) (x : X) :=
  ∃ y, ContactUnit Q y ∧ ¬ SameRow Q x y ∧ (Origin Q x ∨ Same Q x x y)

variable (p : Spine Q e f o)
include p

theorem projection_shift (h : IntrinsicSum Q x w y) :
    (Origin Q x ∨ Same Q x x y) ↔ Projective.pairing Q e x w o := by
  rcases point_origin_split p x with hx | nx
  · obtain rfl := p.pin hx
    exact ⟨fun _ => origin_pair p w,fun _ => Or.inl p.origin⟩
  obtain ⟨_,_,_,m,mx,my⟩ := (by_slides p).mpr h
  have eq := m.compare nx mx my
  constructor
  · intro t
    have r := eq.mpr (t.resolve_left nx)
    exact square_zero_flip p (silent_pair p (fun v rv k => p.origin v ((r v rv).mpr k)))
  intro t
  have silent := (silent_iff p nx).mpr (square_zero_flip p t)
  exact Or.inr (eq.mp fun v rv =>
    ⟨fun k => (p.origin v k).elim,fun k => (silent v rv k).elim⟩)

theorem projection_distinct (h : IntrinsicSum Q x w y) :
    (¬ SameRow Q x y) ↔ ¬ Origin Q w := by
  have g := sum_laws p
  have t := (g.reversible.zero p.origin x).2
  constructor
  · intro n z
    obtain rfl := p.pin z
    exact n (g.single t h)
  intro n r
  exact n (fun v k => p.origin v ((g.cancel t h r v).mpr k))

theorem projection_pythagoras (s : IntrinsicSum Q x w y)
    (xx : Projective.pairing Q e x x n) (ww : Projective.pairing Q e w w r)
    (cross : Projective.pairing Q e x w o) (sum : Plus Q e f n r z) :
    Projective.pairing Q e y y z := by
  have m := Seed.moves p.incidence p.moves
  have yx := add_first p s xx (square_zero_flip p cross) (m.plus_zero xx.1 p.origin)
  have yw := add_first p s cross ww (m.commute p.origin (m.plus_zero ww.1 p.origin))
  exact add_second p s yx yw sum

theorem diagonal_live (ww : Projective.pairing Q e w w r) :
    (¬ Origin Q w) ↔ ¬ Origin Q r := by
  constructor
  · intro nw z
    obtain rfl := p.pin z
    exact nw (diagonal_null p ww)
  intro nr z
  obtain rfl := p.pin z
  exact nr ((pair_unique p ww (origin_pair p _)).symm ▸ p.origin)

theorem unit_interior_iff (anc : Anchor Q e) (x : X) :
    UnitInterior Q x ↔ ∃ r, Projective.form Q e false x x r ∧ SquareValue Q e f r ∧ ¬ Origin Q r := by
  have m := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  constructor
  · rintro ⟨y,b,g,t⟩
    obtain ⟨w,h⟩ := (sum_laws p).reversible.onto x y
    obtain ⟨_,_,xx,_⟩ := pair_value p x x
    obtain ⟨_,_,ww,_⟩ := pair_value p w w
    obtain ⟨_,sum⟩ := m.sum_exists p.origin xx.1 ww.1
    have yy := projection_pythagoras p h xx ww ((projection_shift p h).mp t) sum
    obtain rfl := pair_unique p yy ((pole_pair p anc y).mp b)
    exact ⟨_,⟨_,xx,(add _ _ _).mpr sum⟩,diagonal_square p anc ww,
      (diagonal_live p ww).mp ((projection_distinct p h).mp g)⟩
  rintro ⟨r,⟨_,xx,sum⟩,sq,nr⟩
  obtain ⟨w,ww,zw⟩ := perpendicular_square p anc x sq
  obtain ⟨y,s⟩ := sum_full p x w
  have yy := projection_pythagoras p s xx ww zw ((add _ _ _).mp sum)
  exact ⟨y,(pole_pair p anc y).mpr yy,(projection_distinct p s).mpr
    ((diagonal_live p ww).mpr nr),(projection_shift p s).mpr zw⟩

#print axioms UnitInterior
#print axioms projection_shift
#print axioms projection_distinct
#print axioms projection_pythagoras
#print axioms diagonal_live
#print axioms unit_interior_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
