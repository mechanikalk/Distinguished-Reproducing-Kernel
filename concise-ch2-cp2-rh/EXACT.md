# What exact comparison recovers

The [normalized theorem](exact/RHExactCriterion.lean#L22) is an equivalence. One side asserts the existence of a solution at a self-contacting mark $e$. The other asks for one contact $Q(e,e)$, one witnessed noncontact $\neg Q(x,y)$, and three consistency tests. Every test is on points alone. The proofs use [directions and agreement](Directions.lean) as in (4) and (5).

The question is whether the principle $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ justifies these tests. Specifying how to evaluate the state is essential. The tests below describe one precise evaluation. They have not all been deduced from that equality.

## The three tests

**1. Return every reading.** A point is live if its row contains a contact. Otherwise it is blank. For every live $k$ and every input $x$, there is a representative $v$ with

$$
x\equiv_k v,\qquad Q(k,x)\ \Longleftrightarrow\ Q(v,k).
$$

If $v$ is not blank, every live $y\in A_k$ admits a comparison based at some $a$ with $v\in A_a$ taking $y$ to $a$. The comparison must preserve all readings as specified below. Lean requires a constructive alternative between blank and this second case. [The definition of a returned cell](exact/RHExactCell.lean#L31) makes no reference to the mark $e$.

The [path](incidence/RHIncidencePath.lean#L17) based at $a$ with parameter $v$ compares two rows via at most two shared contacts. It preserves which directions contain a point. [An exact change](exact/RHExactCell.lean#L22) gives an output for every input. For every old test $t$ there must be a test $s$ retaining all its directions such that for each path output $x\mapsto u$,

$$
\operatorname{value}(x,t)=\operatorname{value}(u,s).
$$

Here equality of values means [the very same contact answers](incidence/RHIncidenceTests.lean#L25) when both first entries are probed by the same further path. No numerical values, field, product operation, or group of transformations is supplied.

**2. Agreement of distinct rows determines a direction.** Any two points $x,y$ agree in some live direction $k$. For every other reference $l$ where they agree, either their entire rows coincide or $l\in A_k$. This is the constructive form of uniqueness used here. If the two rows are identical every direction works. No uniqueness of a point name is required.

**3. Compose readings consistently at the unit.** Take any $f$ silent on the direction of $e$, meaning that $Q(f,t)$ fails for every $t\in A_e$. Take any $d$ contacting both $e,f$, and any $k$ contacting $e$. Write $C_k(a,b,z)$ for the [reading of an intersection](diagonal/RHDiagCross.lean#L21). It says that $a,b,z$ lie on the first axis and some $t\in A_f$ and $x$ satisfy
$$
t\equiv_k b,\qquad x\equiv_e a,\qquad x\equiv_f t,\qquad x\equiv_k z.
$$

Require
$$
C_k(a,b,z)\ \land\ C_d(e,a,u)\ \land\ C_k(u,b,v)
\quad\Longrightarrow\quad C_d(e,z,v).
$$

In words, apply the unit comparison to the first input and then read at $k$. The result must also be obtained by reading at $k$ first and applying the unit comparison to that result. The rule quantifies over any such $f,d,k$. Existence of the second direction, its unit and the joint point is proved separately.

## What changed from the previous proof?

| Earlier requirement | What the new proof uses |
|---|---|
| Exchange the order of two paths | Exact comparison on positive cells. [Exchange](exact/RHExactOrder.lean#L59) follows before choosing a unit. |
| Project every input onto every direction | [Return a representative](exact/RHExactReturn.lean#L78). Its existence still has to be supplied. [Its direction](exact/RHExactOrder.lean#L21) follows from the return. |
| All points silent on the first direction form a second direction | [Equalize the first row and the blank](exact/RHExactAgreement.lean#L57). This works on every live direction. |
| Every two points on different directions have a common contact | [Use their common reading](exact/RHExactIncidence.lean#L34). A blank reading would put them on one perpendicular. |
| The two readings separate rows | [Uniqueness of the direction of agreement](exact/RHExactAgreement.lean#L22) gives separation for any two independent directions. |
| Exclude the case where all live points contact themselves | [A joint contact cannot contact itself](exact/RHExactIncidence.lean#L55). A positive witness is constructed. |
| Transfer at the unit and association at the unit | The [single composition rule](exact/RHExactReading.lean#L22) gives both laws. The [converse](exact/RHExactNeeded.lean#L21) works for every live representative of the second direction. |

### Why exchange follows

The [one-column proof](exact/RHExactColumn.lean#L23) takes a change $P$ preserving the comparison of one column containing a contact $Q(k,t)$. Given any paired change $B$, choose $x$ with $Bx=k$. The identity comparison gives a contact of $Pk$ with the returned test. Comparing at $B$ gives the same contact for $B(Px)$. The two orders thus have a common positive reading at $x$. A [previous rigidity result](diagonal/RHDiagCorner.lean) makes them agree everywhere.

Only the step $y\mapsto a$ was requested in returning a live reading. [The next step](exact/RHExactColumn.lean#L55) takes $a$ to $v$. For an arbitrary change $H$, choose $y$ with $Hy=v$ at one returned contact. This identifies $H$ on rows with $P^2$. Moving $B$ through each factor proves exchange. The proof can use the very contact whose invariance is being proved.

[The converse](exact/RHExactReturn.lean#L67) pinpoints the strength of the requirement. Returning positive cells with exact values is equivalent to the earlier contact recovery equation together with exchange. Preserving only the yes/no relation would leave a gap. [The quaternion example](EXACT-EXAMPLE.md) illustrates that distinction outside Lean.

### Why the perpendicular follows

Given a contact and one missing entry, [the blank proof](exact/RHExactAgreement.lean#L34) finds two different rows on the same direction, unless a blank is already available. Their common reading must be blank. For any live $e$, its agreement with that blank then has one direction $f$. Any live point silent on $e$ is a direction where $e$ agrees with the blank. It therefore lies on $f$. Interchanging the roles gives the reciprocal identity. This recovers the [geometry](exact/RHExactGeometry.lean#L22) before selecting $e$ as a unit or using the composition rule.

### Two limits and the selection result

* [Four points](exact/RHExactBoundary.lean#L22) pass exact return, composition, the boxed point-recognition law and even exact comparison for every live change preserving shared contacts. For an explicit reading of this example, let $Q$ mean nonempty intersection on the four subsets of $\{1,2\}$. The rows of $\{1\}$ and $\{1,2\}$ agree in each of their own directions. The test $\{2\}$ distinguishes them. There is no solution at any mark. Thus even these conditions together do not prove test 2.
* [The one-point full table](exact/RHExactBoundary.lean#L55) passes the three tests but has no missing contact. A nonempty carrier by itself does not exclude it.
* The proof [recovers the two motions and directional agreement](exact/RHExactInputs.lean#L64) under the stated tests. [Literal recovery of the archived datum](exact/RHExactCriterion.lean#L63) retains its sign and naming conventions. [Selection](exact/RHExactClosure.lean#L46) and [membership on the partner](exact/RHExactClosure.lean#L22) do not require any outside field. [One solution exists](exact/RHExactClosure.lean#L93) without hypotheses. That existence proof does not identify an arbitrary state satisfying only the short equality.

## Reproducibility

The [input inventory](verification/exact/criterion.tsv) counts the mathematical definitions reached by expanding each actual Lean hypothesis. It stops at logical primitives and omits the proof and conclusion. The geometry uses eight definitions. The normalized input uses nine, adding only `CrossReading`. Reading either named presentation uses twelve, adding `PathSum`, `PathOpposite` and `PathLevel`. These counts describe terminology. The hypotheses to justify are the ones given above.

The [new proofs](verification/exact/inventory.tsv) span fourteen modules, two written definitions and 38 theorems. Six compiler-generated pattern matches are listed separately. All forty written declarations report empty axiom lists. The [joint audit](verification/exact/totals.json) replayed 15,366 declarations in an empty Lean kernel environment and checked 12,207 entire theorem statements for recording. A conditional theorem is recorded with all its hypotheses. This step cannot itself supply the hypotheses.

The [historical comparison](verification/exact/claims.tsv) still has 169 mapped assertions and 29 unmapped. Mapping an assertion to internal work does not certify its full historical wording.

Run `python3 -B audit/check_exact.py --inventory` to check the saved evidence and `python3 -B audit/test_exact.py` for the regression tests. The latter include separate evaluations of all 512 directed three-point tables and 1,024 symmetric four-point tables. Those bounded tests do not classify infinite models. Omit `--inventory` to repeat the single-worker Lean replay with the 9,536 MiB resident memory guard.
