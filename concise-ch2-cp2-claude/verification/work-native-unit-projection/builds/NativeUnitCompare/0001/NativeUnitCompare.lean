import NativeUnitRegions

/-! The compact quadrance and complementary spread measured from the origin locate the point relative to unit contact. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b c r z w k n : X}

def NormTest (Q : X → X → Prop) (e x y : X) :=
  ∃ z r, Projective.pairing Q e z z r ∧ Projective.plus Q e x r y

def UnitPlacement (Q : X → X → Prop) (e x q t : X) :=
  (UnitInterior Q x ↔ NormTest Q e q t ∧ q≠t) ∧
  (ContactUnit Q x ↔ q=t) ∧
  (Beyond Q x ↔ NormTest Q e t q) ∧
  (UnitExterior Q x ↔ NormTest Q e t q ∧ q≠t)

variable (p : Spine Q e f o) (anc : Anchor Q e)
include p anc

theorem norm_test (x y : X) : NormTest Q e x y ↔ NormBelow Q e f x y := by
  have add := p.incidence.projective_plus p.moves
  constructor
  · rintro ⟨_,_,zz,h⟩
    exact ⟨_,diagonal_square p anc zz,(add _ _ _).mp h⟩
  rintro ⟨_,s,h⟩
  obtain ⟨_,zz,_⟩ := perpendicular_square p anc e s
  exact ⟨_,_,zz,(add _ _ _).mpr h⟩

theorem compact_ratio (cent : NormsCentral Q e f) (xx : Projective.pairing Q e x x n)
    (h : Projective.metric Q e true o x q t) :
    SquareValue Q e f t ∧ ¬ Origin Q t ∧ Times Q e f n t q := by
  have m := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨u,sum⟩ := m.sum_exists p.origin (show Radial Q e e from .inl rfl) xx.1
  have form : Projective.form Q e true x x u := ⟨_,xx,(add _ _ _).mpr sum⟩
  have inv := (base_spread p anc form).mp (show Projective.spread Q e true o x t from ⟨q,h⟩)
  have st := square_inverse p cent (square_sum p anc (unit_square p) (diagonal_square p anc xx) sum) inv
  have nt := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr inv) p.unit).2
  obtain ⟨z,mul⟩ := p.product xx.1 (product_axes inv).2
  have tq := p.right_dist sum (p.unit_left (product_axes inv).2) mul inv
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,w⟩ := h
  exact ⟨st,nt,m.cancel p.origin tq ((add _ _ _).mp w) ▸ mul⟩

theorem unit_placement (c : Abelian Q e f) (h : Projective.metric Q e true o x q t) :
    UnitPlacement Q e x q t := by
  have cent : NormsCentral Q e f := unit_central c
  obtain ⟨n,_,xx,_⟩ := pair_value p x x
  obtain ⟨st,nt,mul⟩ := compact_ratio p anc cent xx h
  have one := p.unit_left (product_axes mul).2
  have low := (norm_test p anc q t).trans (norm_mul_iff p cent st nt (c mul) (c one))
  have high := (norm_test p anc t q).trans (norm_mul_iff p cent st nt (c one) (c mul))
  have eq : q=t ↔ n=e := ⟨fun k => p.cancel_right nt (k ▸ mul) one,
    fun k => p.incidence.rays.single (k ▸ mul) one⟩
  exact ⟨(unit_less p anc xx).trans (and_congr low (not_congr eq)).symm,
    (unit_boundary p anc xx).trans eq.symm,
    (unit_ge p anc c xx).trans high.symm,
    (unit_greater p anc c xx).trans (and_congr high (not_congr eq)).symm⟩

#print axioms NormTest
#print axioms UnitPlacement
#print axioms norm_test
#print axioms compact_ratio
#print axioms unit_placement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
