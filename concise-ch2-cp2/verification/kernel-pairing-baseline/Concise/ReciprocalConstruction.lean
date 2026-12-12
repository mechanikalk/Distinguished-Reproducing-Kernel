import Concise.ProjectiveConstruction

/-!
Literal reciprocal/division incidence recipes and independent node validity.
Public names remain in ProjectiveReciprocal. No coefficient theorem is used
for validity. Reciprocal is valid at zero and outputs affine infinity;
finite division retains its nonzero denominator domain. The calibrated
complex projective extension, including its scalar/module substrate, is retained.
-/
noncomputable section
namespace Concise.ProjectiveReciprocal
open Matrix ProjectiveArithmetic ProjectiveArithmetic.Construction

def negativeDiagonal : Construction .point := .meet infinity (.join I U)


def verticalUnit : Construction .line := .join I Y


def reciprocalPivot (p : Construction .point) : Construction .point :=
  .meet (.join O (raise p)) verticalUnit


def reciprocalOrdinate (p : Construction .point) : Construction .point :=
  .meet (.join (reciprocalPivot p) X) yAxis


def reciprocalRecipe (p : Construction .point) : Construction .point :=
  .meet (.join (reciprocalOrdinate p) negativeDiagonal) xAxis


def reciprocalConstruction : Construction .point := reciprocalRecipe A


def divisionConstruction : Construction .point := mulRecipe A (reciprocalRecipe B)


theorem reciprocal_valid (a b : ℂ) :
    Valid (coordinates a b) reciprocalConstruction := by
  simp [reciprocalConstruction, reciprocalRecipe, reciprocalOrdinate,
    reciprocalPivot, verticalUnit, negativeDiagonal, raise, upper,
    I, U, xAxis, yAxis, infinity, O, X, Y, S, A,
    Valid, eval, coordinates, frame, numberPoint, cross_apply,
    Matrix.cons_eq_zero_iff]


theorem division_valid (a b : ℂ) (hb : b ≠ 0) :
    Valid (coordinates a b) divisionConstruction := by
  simp [divisionConstruction, mulRecipe, reciprocalRecipe, reciprocalOrdinate,
    reciprocalPivot, verticalUnit, negativeDiagonal, raise, upper,
    I, U, xAxis, yAxis, infinity, O, X, Y, S, A, B,
    Valid, eval, coordinates, frame, numberPoint, cross_apply,
    Matrix.cons_eq_zero_iff, hb]


end Concise.ProjectiveReciprocal
