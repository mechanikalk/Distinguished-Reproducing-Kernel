# Reciprocal weights and adjoint return

The [first-reader guide](../../../v2/output/datum-return-review.md) explains
the starting assumptions and works through the two possible scales at
$n=3$. The [offline packet](../../../v2/output/datum-return-review.zip)
includes the source definitions, a glossary and the saved proof records.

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

### Check the saved evidence offline

Extract the ZIP and run `python3 -B check_saved.py` in the extracted folder with
Python 3.11 or later. The launcher uses the bundled sources, saved kernel
records, fingerprints and the original rejection tests. It needs neither
Git nor Lean. Passing these checks confirms agreement with the recorded
evidence. It does not recheck proof terms.

### Verify from a Git checkout

The commands below run from the repository root. The saved-record check
uses the selection commit. A full Lean replay also needs the modular
proof archive at the second commit.

```sh
git cat-file -e '4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69^{commit}'
git cat-file -e '77923b8e59525c5efb65dda1de41e2c162833c87^{commit}'
```

If either object is missing, fetch the selection branch and repeat the
two checks. A shallow clone may need more history.

```sh
git fetch --no-tags origin refs/heads/codex/kernel-selection
# If a shallow copy still lacks the older checkpoint
git fetch --no-tags --deepen=12 origin refs/heads/codex/kernel-selection
```

To check the saved records directly in the checkout, run

```sh
python3 -B concise-ch2-cp2-rh/verification/datum-return/check_returns.py
```

### Replay the proofs in Lean

The [modular builder](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/77923b8e59525c5efb65dda1de41e2c162833c87/concise-ch2-cp2-modular/check.py#L16-L18)
requires a specific Lean 4.29.1 executable for Apple silicon. The
serialized proof terms are compiler-specific. If the binary lives
elsewhere, set `MODULAR_LEAN` to its absolute path. Check the hash
before starting.

```sh
export MODULAR_LEAN="${MODULAR_LEAN:-$HOME/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean}"
printf '%s  %s\n' b48bc5ab229bd8b320a224b87e20fc428dba6fa8a1c054bd4fa6def846e19997 "$MODULAR_LEAN" | shasum -a 256 -c -
```

The guard uses one Lean process at a time and a 9,536 MiB limit.
It needs process-list access through `/bin/ps`. Let any other Lean or
Lake jobs finish. From the repository root run

```sh
cd concise-ch2-cp2-rh/verification/datum-return
python3 -B check_returns.py --replay
```

The checker stages the pinned sources, applies the earlier
[cycle patch](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/audit/direct-cycle.patch) and replays the dependencies
in an empty kernel. To reuse the compiled predecessors, add
`--prepared /absolute/path/to/.build/base/.build/compact`. This option
still requires the two Git objects and the pinned executable. Both
new packages are compiled in either mode.

The public statements can be inspected in the [weight proof guide](../../reciprocal-return/README.md)
and [adjoint proof guide](../../adjoint-return/README.md).
