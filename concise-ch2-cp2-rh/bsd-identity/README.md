# Which multiplicity does the table see?

[bi_return](BIReturn.lean) proves [BIResult](BIReturn.lean#L22) from the exact input of [polar_select](../polarization/RHPolarSelection.lean#L46). Read [BISplit](BISplit.lean#L25) for one actual split and [BILocal](BILocal.lean#L23) for the direct test of the paper's local formula.

There are two finite rank–order equalities. They use **one fixed graph**, one turn and one squared displacement $z=(ih)^2$. Keeping a signed $h$ picks out one line at a zero. Retaining every sign over $z$ gives two orthogonal lines. Their different multiplicities are visible in the returned columns.

| Observation at the split | Measured rank | Order in $z$ | First nonzero coefficient at the selected prime |
|---|---:|---:|---:|
| A signed state and the trace of one traversal | 1 | 1 | 1 |
| Both signs and the area of the two return differences | 2 | 2 | 2 |

[bi_balance](BIBalance.lean) proves the equivalences on every realized finite order with the given midpoint test. Away from a trace zero the return area is live and there is no signed state. [bsd_family](../bsd/BSDFamily.lean) supplies the realizations of nonempty orders. The area law also holds for the empty order. At $1+i$ the original [split cell](../bsd/BSDClass.lean) and a prime order are supplied, and every such order has a graph fixed before any cell is chosen. At this prime the tests in the table are equivalent to [separation on doubling](../bsd/BSDCell.lean). No rational point construction is needed for the comparison.

## The two readings of a cell

The complexity work on forgetting a reading motivated the original [two-table test](../bsd/README.md#what-survives-a-repeated-reading). At a split the two signed displacements produce exactly the same original labels. [bi_hidden_read](BIRead.lean) proves that doubling the first arguments distinguishes the two cells **if and only if** their mixed Gram pairing is blank. The proof works for all representatives, all eligible states and every allowed pair of doubled inputs.

[BIRankTwo](BIRank.lean) requires two orthogonal states with a live two-by-two Gram minor, and every state must be proportional to one of these two against every retained test. Its definition contains no trace. [bi_signs](BISigns.lean) exhausts the lifts of a nonblank square by rows. At a trace zero [positivity](../bsd/BSDPositive.lean) rules out the blank square. [bi_line](BIGram.lean) propagates a common scale at equal signed rows, and orthogonality separates different signed rows. [bi_rank](BIRank.lean) proves both the lower bound and the upper bound.

## Which area vanishes?

Write the existing two columns as $M=((u,h),(v,g))$ in column order, and write $c=u+g$. This is shorthand for recovered rows. [hv_area](../hp-coefficient/HVArea.lean) measures $ug-vh=n$, the positive norm of the endpoint. This area stays live at a zero.

The original [return](../hp-coefficient/HVEnd.lean) sends the second column back to the negative norm and a blank position at a trace zero, after clearing the traversal factors. [BITarget](BIOrder.lean) allows any row in place of that norm. The original second slot alone forces the target to agree with $n$. We then ask what happens when **both** input slots are tested against that same target. This choice of observation is explicit. Reproduction has not been shown to prefer this observation over the signed test.

[BIPass](BIPass.lean) feeds each returned column into the same slots again. It uses the [existing rule](../hp-coefficient/HVMix.lean) for changing the incoming pair and the traversal together. The columns and the rule for arbitrary incoming pairs are supplied on the fixed realization by [HVCopy](../hp-coefficient/HVCopy.lean) and [HVPort](../hp-coefficient/HVPort.lean). No matrix or polynomial library enters Lean.

[bi_factor](BIPass.lean) and [bi_areas](BIColumns.lean) give the following identities. The formulas express results of the measurements.

$$
R=M^2+nI=cM,\qquad D=\det R=n c^2.
$$

At a zero of $c$, both columns of $R$ vanish. [bi_mixed_diag and bi_mixed_off](BIMixed.lean) use the two mixed areas to show that the actual changes of those columns are $tM$, where $t$ is the first change of $c$. Hence the constant and linear terms of $D$ vanish and its quadratic term is the area $nt^2$ of those changes. It is live by [hv_live](../hp-coefficient/HVRealize.lean). This is [BIOrderTwo](BIColumns.lean), tested directly on the columns. [bi_measure](BIMeasure.lean) determines every value and every leading reading up to agreement of rows.

There is an exact check at other shifts. Let $t(z,s)$ be the [mixed change of the trace](../hp-coefficient/HVArithmetic.lean). At a zero $z$ and any aligned gap $d$ the [change law](BIOrder.lean) gives

$$
D(z+d)=d^2 n\,t(z,z+d)^2.
$$

At coincident rows the factor agrees with the independently measured quadratic coefficient. No division by a gap or a vanishing trace occurs.

## Direct comparison with the paper

The [paper](https://zenodo.org/records/20807682) motivates checking the [local Euler determinant](../../papers/bsd-compact-dual/tex/main.tex#L356) on these very columns. [BIShift](BIEuler.lean) subtracts one common row from the two diagonal entries. [bi_polynomial](BIEuler.lean) derives $\det(M-sI)+sc=n+s^2$ from the old area, where $s$ here denotes a scalar row. At a prime endpoint [the trace is forced](../bsd/BSDCoefficient.lean) to be $c=1+n+z$.

If one tries $M$ as the good-prime block with prime size $n$, the cleared local denominator at the central parameter would be $n^2\det(I-M/n)$. [bi_local](BILocal.lean) proves on every prime order that

$$
\det(M-nI)=n(1+n-c)=-nz.
$$

This area is zero exactly when $z$ is blank. At a trace zero it is the live row $n(1+n)$. For the selected prime, $n=2$ and $z=-3$, giving $6$. All three calculations use the same unscaled columns $((-1,-3),(1,1))$. The two zero tests are therefore disjoint. A change from one to the other cannot just relabel the same zero.

This is a test of the proposed substitution. It neither supplies a Frobenius action nor claims good reduction of a curve at two. The order of a global continued L-function cannot be read off from vanishing of any single local denominator. The calculation leaves room for a global comparison.

The [common-span argument](../../papers/bsd-compact-dual/tex/main.tex#L324) needs to specify which independent directions are retained and how their multiplicities pass through the comparison. A classical identification must account for rational points modulo torsion and the order in the analytic variable at the center for the **same** curve. There is no such dictionary for arbitrary elliptic curves here. Preserving a zero set alone cannot suffice, as the two tested multiplicities show. No full BSD leading coefficient formula follows.

## Reproduction and dependencies

The package imports [BSDReturn](../bsd/BSDReturn.lean) through local modules. Its arithmetic, comparison laws, prime orders, realizations and midpoint tests come from that proof and its [audited dependencies](../bsd/README.md#audit). The sibling complexity development motivated the repeated observation and supplies no imported premise. The paper supplies questions only. The general proof gives the conclusion at every recovered unit and every turn before using the recording rule. [bi_model](BIModel.lean) applies it via the original recovery theorem to the separate closed model.

[check_identity.py](check_identity.py) uses the [shared checker](../bsd-points/check_points.py) and pins the original [BSD ledger](../verification/bsd/summary.json). It checks the public binders, the ancestry and separation of the observations, the model boundary and the dependencies of each helper. The [negative controls](test_identity.py) include inserting either answer into the other test and inserting the trace into the shifted area. Exact coordinate controls walk the same order twice and use three coefficients to check the area, including the repeated root. No diagnostic result is an input to Lean.

Run in the separate copy with the prepared compiler and base archive.

~~~sh
python3 -B bsd-identity/check_identity.py --build
python3 -B bsd-identity/check_identity.py --replay
python3 -B bsd-identity/check_identity.py --inventory
python3 -B bsd-identity/test_identity.py
~~~

The [summary](../verification/bsd-identity/summary.json) and [kernel record](../verification/bsd-identity/kernel.json.gz) inventory dependencies. The general result inherits Lean types, quantifiers over predicates, connectives, products, equality, eliminations, reduction and kernel checking. The closed model also inherits the tower indexed by Lean natural numbers through `polar_closed`. The [dependency record](../bsd/README.md#audit) still applies. No independent checker or proof with the original logical suppliers removed has replaced these host rules.

The [fresh replay](../verification/bsd-identity/replay.txt) compiled 343 sources. The 17 new modules contain 36 theorems and 15 definitions, all with empty axiom reports. The guard stopped RHProjectionPoint, RHGapCount and HKRead after object write. It discarded those objects and repeated all three successfully under the same limits. The independent general replay checked 4,098 declarations including 3,328 theorems without Lean natural numbers or the field model. The locked baseline of 82 host declarations and 14 project primitives was unchanged. With the closed example the replay checked 7,350 declarations including 5,769 theorems. It rejected a corrupted proof of the public theorem. The saved inventory and all nine new regression tests passed.

The original [common checks](../bsd/README.md#audit) remain current. The lock tests, thermodynamics inventory and 134 regressions, BSD inventory and 22 regressions, and both downstream point and contact inventories passed again. The earlier thermodynamics replay and its single-reservation procedure are documented there.
