import Drk.Papers.NoFreeParameters.OctonionicBoundaryObstruction

open Drk.FPL.OctonionicBoundaryObstruction Drk.FPL.BoundaryInvariantLine

example (z : Vertical) : beta (1, 0) (0, z) = z := beta_one_pure z
example : Function.Surjective (fun p : Horizontal × Horizontal => beta p.1 p.2) :=
  beta_surjective
example : Set.range (fun p : Boundary × Boundary => bracket p.1 p.2) =
    {p : Boundary | p.1 = 0} := bracket_range
example (x y : Horizontal) : beta y x = -beta x y := beta_swap x y
example (b : Bool) (x y : Horizontal) :
    octMul (horizontalSymmetry b x) (horizontalSymmetry b y) =
      horizontalSymmetry b (octMul x y) := horizontal_preserves_product b x y
example (b : Bool) (x y : Horizontal) :
    beta (horizontalSymmetry b x) (horizontalSymmetry b y) =
      verticalSymmetry b (beta x y) := beta_covariant b x y
example (b : Bool) (x y : Boundary) :
    bracket (boundarySymmetry b x) (boundarySymmetry b y) =
      boundarySymmetry b (bracket x y) := bracket_covariant b x y
example (b : Bool) (x y : Boundary) :
    boundaryGram (boundarySymmetry b x) (boundarySymmetry b y) = boundaryGram x y :=
  boundary_preserves_gram b x y
example : ¬ HasInvariantLine verticalSymmetry := no_invariant_line

example (r : ℝ) (x y z : Horizontal) :
    beta (r • x + y) z = r • beta x z + beta y z := by
  rw [beta_add_left, beta_smul_left]
example (x : Horizontal) : beta x x = 0 := beta_self x
example (x y z : Boundary) : bracket (bracket x y) z = 0 := bracket_bracket_left x y z
example (x y z : Boundary) : bracket x (bracket y z) = 0 := bracket_bracket_right x y z
example (b : Bool) : horizontalSymmetry b (1, 0) = (1, 0) := horizontal_fixes_real b 1

#print axioms beta_add_left
#print axioms beta_add_right
#print axioms beta_smul_left
#print axioms beta_smul_right
#print axioms beta_self
#print axioms bracket_bracket_left
#print axioms bracket_bracket_right
#print axioms horizontal_fixes_real
#print axioms octConj_involutive
#print axioms beta_other_convention
#print axioms beta_one_pure
#print axioms beta_surjective
#print axioms bracket_range
#print axioms beta_swap
#print axioms vertical_preserves_gram
#print axioms vertical_preserves_cross
#print axioms horizontal_preserves_product
#print axioms horizontal_preserves_conj
#print axioms beta_covariant
#print axioms bracket_covariant
#print axioms boundary_preserves_gram
#print axioms cycle_span_nonzero_head
#print axioms no_invariant_line
#print axioms no_invariant_line_of_contains
