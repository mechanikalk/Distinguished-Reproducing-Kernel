# Arithmetic Lean Ground Rules

This note records the constraints for any future Lean development of arithmetic
from DRK/FPL.

## Hard Constraints

- Do not import non-FPL Lean libraries.
- For the arithmetic-from-closure project, do not import FPL theorem modules
  either.  FPL may be read as reference material, but the arithmetic file must
  not trust upstream theorem chains.
- Be hyper-rigorous about primitives.  Do not introduce structures, APIs,
  certificates, ledgers, or abstractions unless the mathematics forces them.
- Avoid toy Peano arithmetic unless the closure equation itself forces the
  relevant successor/addition structure.
- Do not start with `Nat`, `zero`, `succ`, `add`, `one`, or `two` as assumed
  mathematical background.
- Ideally, the only primitive starting point is the relevant closure equation.
  Everything else should be introduced only when it is derived from, required
  by, or explicitly encoded in that equation.
- Read the DRK equation itself as the mathematical statement that logic must
  produce logic to be logical.  Do not introduce a separate generic
  "logic-produces-logic" API unless the equation later forces that separation.
- Treat DRK as the minimum equation: domain, closure, input, reproduced basis,
  produced output, and the equation relating them.
- Anything that does not come from the DRK equation/domain datum is
  metalogical by definition.  It may guide prose or interpretation, but it
  should not appear as mathematical content in the arithmetic Lean file.

## Working Principle

The Lean file should not prove that ordinary arithmetic can be rebuilt in Lean.
It should test whether DRK/FPL exact closure itself generates the formal roles
that later deserve the names `1`, `2`, addition, operators, constants, or
integrals.

If a proposed definition does not arise from the equation, it belongs in prose
or scratch notes, not in the formal arithmetic file.
