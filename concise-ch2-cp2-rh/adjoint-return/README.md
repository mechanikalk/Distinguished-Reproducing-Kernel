# The two scalar returns

The [first-reader guide](../../v2/output/datum-return-review.md) explains the
datum and gives a worked example. The [review packet](../../v2/output/datum-return-review.zip)
includes the sources needed to check the saved records offline.

The only input to `native_mixed` is the input of `polar_select`.
The proof takes the selected pair of tables at each unit, constructs a
quarter turn and the first Gaussian prime, and uses the existing proofs
`first_atom`, `packet` and `contact_tables`. It requires no choice of
distinct representatives on the axis. The closed instance uses
`polar_closed` and `polar_recover`.

In coordinates the prime is p = 1 + i, with squared norm 2. The action on
the second argument has multiplier d with conjugate 1/p. Acting by p and
d preserves every mixed entry of the contact relation and both tables.
The [public statement](NativeMixed.lean#L22) exhibits the return at the
unit and the equation $d^* p = 1$. The earlier [reciprocal loop](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/RHAdjoint.lean#L44)
then gives return on every row. The adjoint of $p$ itself fails to
return any nonzero row. This proves that the original return laws
admit such a pair on every solution. It says nothing about whether a
particular classical zeta zero has this multiplier.

The [verification instructions](../verification/datum-return/README.md#verification) cover both
packages. The checker applies the locked cycle patch, replays the
general proof separately and compares its three binder domains with
the original selection theorem. The closed instance uses the inherited
natural number construction only through `polar_closed`.
