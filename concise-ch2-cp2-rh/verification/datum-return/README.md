# Reciprocal weights and adjoint return

The three general statements start with the same type, relation and datum
as `polar_select`. The datum asks for one positive entry, exact return of
entries and exact return of local readings. The proofs recover a unit
and apply at every admissible unit. Scalar equality means agreement of
rows.

1. [The arithmetic graph](../../reciprocal-return/RRDirect.lean#L115) derives
   the reciprocal test, the base and the complementary successors before
   comparison with the compact diagonal. The same view advances the first
   successor and reproduces the base. [The uniqueness proof](../../reciprocal-return/RRSelection.lean#L69)
   tests both roles on one graph. The [shifted graph](../../reciprocal-return/RRScale.lean)
   explains why the successor rule alone cannot fix the base.
2. [Return from either face](../../reciprocal-return/RRReturn.lean#L66) recovers
   the contact relation, proves the cycle and probe comparisons, and
   identifies the derived graph at the [compact diagonal](../../reciprocal-return/RRComparison.lean).
   The proof stops at equality of these rows.
3. [Mixed adjoint return](../../adjoint-return/NativeMixed.lean#L62) constructs
   a pair of actions preserving the contact relation and both tables.
   The partner adjoint returns the input. The original adjoint misses every
   nonzero row in this example. This distinguishes two operations within
   the datum. It makes no assertion about a classical zero.

The [weight example](../../reciprocal-return/RRModel.lean) and the
[adjoint example](../../adjoint-return/NativeMixed.lean#L79)
use the existing `polar_closed` witness to show that the hypotheses can be
realized. Only these examples inherit the field construction using Lean's
`Nat`. The general proofs use the original logical foundation of
`polar_select`. They add no axioms or host declarations.

## Verification

Run from this directory with Python 3.11 or later. The commands read the
existing local Git objects for the compact-dual selection at
`4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. A clone containing only the
history of main may lack this commit on `codex/kernel-selection`.
The checker uses a temporary copy and never switches branches or fetches
dependencies.

```sh
python3 -B check_returns.py
python3 -B check_returns.py --replay
```

The first command checks the saved kernel records, the source hashes,
the original binder domains and the negative controls. The second also
rebuilds the proofs and replays them in an empty kernel. It uses the
existing Lean 4.29.1 compiler and the shared 9,536 MiB guard. The upstream
builder gets its modular proof terms from `77923b8e59525c5efb65dda1de41e2c162833c87`
and the height and frame terms from the selection checkpoint. The proof
loaders belong to the build. The kernel rechecks the terms reached by
the public statements.

To reuse an existing prepared predecessor build, pass its absolute
`.build/base/.build/compact` directory to `--replay --prepared`. Both
new packages are still compiled and their full kernel records must
match the saved records. See the [weight proof guide](../../reciprocal-return/README.md)
and [adjoint proof guide](../../adjoint-return/README.md).
