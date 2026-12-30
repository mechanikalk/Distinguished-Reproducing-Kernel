# The two scalar returns

The only input to `native_mixed` is the input of `polar_select`.
The proof takes the selected pair of tables at each unit, constructs a
quarter turn and the first Gaussian prime, and uses the existing proofs
`first_atom`, `packet` and `contact_tables`. It requires no choice of
distinct representatives on the axis. The closed instance uses
`polar_closed` and `polar_recover`.

In coordinates the prime is p = 1 + i, with squared norm 2. The action on
the second argument has multiplier d with conjugate 1/p. Acting by p and
d preserves every mixed entry of the contact relation and both tables.
The adjoint of d returns the row after acting by p. The adjoint of p fails
to return any nonzero row. This proves that the original return laws
admit such a pair on every solution. It says nothing about whether a
particular classical zeta zero has this multiplier.

Run the following from the compact-dual root. The first command checks
the saved inventory. The second replays the proof with the prepared
base and the shared Lean guard.

```sh
python3 -B adjoint-return/check_return.py
python3 -B adjoint-return/check_return.py --replay
```

To reuse the selected geometry, append `--selection-cache .build/thermal-stage`.
The checker compares the staged sources after applying the locked cycle
patch. It then replays all dependencies in an empty kernel, checks the
general theorem separately, and compares its three binder domains with
the original selection theorem.
