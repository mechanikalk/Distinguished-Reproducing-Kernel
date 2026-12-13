import NativeUnitInterior
import NativeUnitOrder
import NativeUnitExterior

/-! Two incidence tests express the two comparisons with the unit. Their joint coverage is equivalent to comparability of represented norms. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b c r z w k n : X}

open PencilMoves (product_axis zero_axis)

def UnitExterior (Q : X → X → Prop) (x : X) := Beyond Q x ∧ ¬ ContactUnit Q x

def UnitCoverage (Q : X → X → Prop) :=
  ∀ x, UnitInterior Q x ∨ ContactUnit Q x ∨ UnitExterior Q x

def NormComparison (Q : X → X → Prop) (e f : X) :=
  ∀ a b, SquareValue Q e f a → SquareValue Q e f b →
    NormBelow Q e f a b ∨ NormBelow Q e f b a

theorem unit_central (c : Abelian Q e f) : NormsCentral Q e f :=
  fun {_ _ _ _ _} _ _ _ m => c m

variable (p : Spine Q e f o)
include p

theorem unit_square : SquareValue Q e f e := ⟨_,_,adjoint_unit p,p.unit_left (.inl rfl)⟩

theorem unit_boundary (anc : Anchor Q e) (xx : Projective.pairing Q e x x n) :
    ContactUnit Q x ↔ n=e :=
  ⟨fun b => pair_unique p xx ((pole_pair p anc _).mp b),
    fun h => (pole_pair p anc _).mpr (h ▸ xx)⟩

theorem unit_less (anc : Anchor Q e) (xx : Projective.pairing Q e x x n) :
    UnitInterior Q x ↔ NormBelow Q e f n e ∧ n≠e := by
  have add := p.incidence.projective_plus p.moves
  apply (unit_interior_iff p anc x).trans
  constructor
  · rintro ⟨r,⟨_,v,w⟩,s,k⟩
    obtain rfl := pair_unique p v xx
    have t := (add _ _ _).mp w
    exact ⟨⟨r,s,t⟩,(norm_strict p t).mpr k⟩
  rintro ⟨⟨r,s,t⟩,k⟩
  exact ⟨r,⟨_,xx,(add _ _ _).mpr t⟩,s,(norm_strict p t).mp k⟩

theorem unit_ge (anc : Anchor Q e) (c : Abelian Q e f) (xx : Projective.pairing Q e x x n) :
    Beyond Q x ↔ NormBelow Q e f e n := by
  refine ⟨fun b => exterior_gap p anc b xx,?_⟩
  rintro ⟨_,sq,k⟩
  exact exterior_contact p anc c xx sq k

theorem unit_greater (anc : Anchor Q e) (c : Abelian Q e f) (xx : Projective.pairing Q e x x n) :
    UnitExterior Q x ↔ NormBelow Q e f e n ∧ n≠e :=
  and_congr (unit_ge p anc c xx) (not_congr (unit_boundary p anc xx))

theorem unit_no_contact (anc : Anchor Q e) (h : UnitInterior Q x) : ¬ ContactUnit Q x := by
  obtain ⟨_,v,_,nz⟩ := (unit_interior_iff p anc x).mp h
  exact fun b => nz ((pole_zero p anc v).mpr b)

theorem unit_separate (anc : Anchor Q e) (h : UnitInterior Q x) : ¬ Beyond Q x := by
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  obtain ⟨le,ne⟩ := (unit_less p anc xx).mp h
  exact fun b => ne (norm_antisymm p le (exterior_gap p anc b xx))

theorem unit_origin (anc : Anchor Q e) : UnitInterior Q o := by
  apply (unit_less p anc (origin_pair p o)).mpr
  have m := Seed.moves p.incidence p.moves
  exact ⟨⟨e,unit_square p,m.commute p.origin (m.plus_zero (.inl rfl) p.origin)⟩,
    fun h => p.unit (h ▸ p.origin)⟩

theorem unit_coverage_iff (anc : Anchor Q e) (c : Abelian Q e f) :
    UnitCoverage Q ↔ NormComparison Q e f := by
  have cent : NormsCentral Q e f := unit_central c
  constructor
  · intro cov u v su sv
    obtain ⟨_,_,_,mu⟩ := id su
    obtain ⟨_,_,_,mv⟩ := id sv
    rcases p.split (product_axis mu) with zero|nz
    · exact .inl ⟨_,sv,(Seed.moves p.incidence p.moves).commute p.origin
        ((Seed.moves p.incidence p.moves).plus_zero (product_axis mv) zero)⟩
    obtain ⟨k,rk,nk,uk,ku,_⟩ := p.two_sided_inverse (product_axis mu) nz
    have sk := square_inverse p cent su uk
    obtain ⟨n,t⟩ := p.product rk (product_axis mv)
    obtain ⟨x,xx,_⟩ := perpendicular_square p anc e (square_product p cent sk sv t)
    have le := norm_mul_iff p cent sk nk ku t
    have ge := norm_mul_iff p cent sk nk t ku
    rcases cov x with i|b|g
    · exact Or.inr (ge.mp ((unit_less p anc xx).mp i).1)
    · have eq := (unit_boundary p anc xx).mp b
      exact Or.inl (le.mp (eq.symm ▸ norm_refl p (show Radial Q e e from .inl rfl)))
    · exact Or.inl (le.mp (exterior_gap p anc g.1 xx))
  intro cmp x
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  rcases contact_split p anc x with b|nb
  · exact .inr (.inl b)
  have ne := (not_congr (unit_boundary p anc xx)).mp nb
  rcases cmp _ _ (diagonal_square p anc xx) (unit_square p) with l|r
  · exact .inl ((unit_less p anc xx).mpr ⟨l,ne⟩)
  exact .inr (.inr ((unit_greater p anc c xx).mpr ⟨r,ne⟩))

#print axioms UnitExterior
#print axioms UnitCoverage
#print axioms NormComparison
#print axioms unit_central
#print axioms unit_square
#print axioms unit_boundary
#print axioms unit_less
#print axioms unit_ge
#print axioms unit_greater
#print axioms unit_no_contact
#print axioms unit_separate
#print axioms unit_origin
#print axioms unit_coverage_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
