# Experimental diagonal moments

These results enter the [constructed example](../adjoint-kernel/RHJoinedReturn.lean#L63) separately from the [Hermitian kernel proof](../adjoint-kernel/RHJoinedAdjoint.lean). The general selection and adjoint theorems use no cuts.

For nonnegative orders \(k,j\), the [weight](RHCutDecode.lean) on the positive count \(n\) is \(n^{-2-k}(1-1/n)^j\) in ordinary coordinates. The [finite sections](RHCutSum.lean) use the compact diagonal. The [intervals](RHCutInterval.lean) have width \(1/n\). [Location](RHCutPrecision.lean), [existence](RHCutValue.lean) and [pointwise uniqueness](RHCutUniqueValue.lean) concern cuts on the recovered rational axis. The [last lemma](RHCutSplit.lean) splits a finite sum into the two adjacent orders using \(1/n+(1-1/n)=1\).

The [combined empty-kernel replay](../verification/adjoint-kernel/replay.txt) includes the 38 theorems and four definitions here. The [recording theorem](../adjoint-kernel/RHJoinedRecord.lean) puts the cut results on the same solution. The split concerns finite sums and makes no assertion about complex zeros.
