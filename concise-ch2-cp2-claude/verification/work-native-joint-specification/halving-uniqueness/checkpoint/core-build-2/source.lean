import NativeJointOperatorScalarsCore
set_option genInjectivity false

/-! Additive halving is a two-sided inverse of doubling and therefore unique.
Its commutation with additive point maps follows from uniqueness/injectivity.
Existence is explicit in these generic hypotheses. This is uniqueness of one
operation on a fixed point group, not uniqueness of the whole CH²/CP² datum. -/
namespace Concise.NativeJointHalvingUniquenessCore
open NativeJointOperatorScalarsCore
universe u
variable {Point : Type u} (G : PointGroup Point)
variable (H : Point → Point) (hadd : G.Additive H)
variable (hdouble : ∀ x, G.add (H x) (H x) = x)
include hadd hdouble

theorem halve_double (x : Point) : H (G.add x x) = x :=
  (hadd x x).trans (hdouble x)

theorem doubling_injective {x y : Point} (h : G.add x x = G.add y y) : x = y :=
  (halve_double G H hadd hdouble x).symm.trans
    ((congrArg H h).trans (halve_double G H hadd hdouble y))

/-- The competing map need not be assumed additive. -/
theorem halving_unique (F : Point → Point)
    (hf : ∀ x, G.add (F x) (F x) = x) (x : Point) : F x = H x :=
  doubling_injective G H hadd hdouble ((hf x).trans (hdouble x).symm)

theorem commutes_additive (F : Point → Point) (hf : G.Additive F) (x : Point) :
    H (F x) = F (H x) := by
  apply doubling_injective G H hadd hdouble
  exact (hdouble (F x)).trans ((congrArg F (hdouble x)).symm.trans (hf (H x) (H x)))

theorem commutes_quarterTurn (J : QuarterTurn G) (x : Point) :
    H (J.act x) = J.act (H x) :=
  commutes_additive G H hadd hdouble J.act J.additive x

/-- A competing halving map inherits additivity from the unique one. -/
theorem any_halving_additive (F : Point → Point)
    (hf : ∀ x, G.add (F x) (F x) = x) : G.Additive F := by
  intro x y
  rw [halving_unique G H hadd hdouble F hf (G.add x y),
    halving_unique G H hadd hdouble F hf x, halving_unique G H hadd hdouble F hf y]
  exact hadd x y

end Concise.NativeJointHalvingUniquenessCore
