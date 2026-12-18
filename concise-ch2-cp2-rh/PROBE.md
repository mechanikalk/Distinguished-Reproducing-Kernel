# Where the three motion properties enter

**The selection proof remains valid with its original input.** The December 16 checkpoint at commit `bf4466d28` distinguishes the English proposal from the named Lean condition. The [archived definition and comparison of copies](ECHO.md) show where that distinction matters.

| Starting point | What follows | What still has to be supplied |
|---|---|---|
| Exact equality of comparison before and after evaluation | All corresponding answers agree, including their scale | A definition of evaluation that explains which readings must exist and how they compose |
| [The archived Lean condition](ECHO.md) | Selection of the equation and both faces at the recovered unit | Among other conditions, a shift preserving agreement and a contact-preserving turn, each defined everywhere and onto |
| [The previous comparison test](exact/RHExactCriterion.lean#L22) | The motions and the same solution at a self-contacting mark | Returned cells, uniqueness of the common direction for unequal rows, one-way composition, a self-contact and a noncontact |
| [The new comparison test](probe/RHProbeCriterion.lean#L22) | The motions, selection and then uniqueness of the common direction | Returned cells, a common reading with a local test on blank readings, equality of the two composition results, a self-contact and a noncontact |

The last two rows describe **equivalent** conditions for a normalized solution. The new proof changes which facts are proved first. It does not lower the logical strength of the whole condition. No new definition has been added to the input language.

## What the local test says

Use [directions and agreement](Directions.lean) from (4) and (5). A live reference has at least one contact. Write $B_k(x)$ if $x$ has no contact in $A_k$. A [returned cell](exact/RHExactCell.lean#L31) $R(f,i,j)$ returns $j$ for the input $i$ along $f$. This carries the full [comparison requirements](EXACT.md), including existence of a comparison path in the live case.

For any two rows, find a live $k$ where they agree. At this $k$, require

$$
 B_k(f)\land B_k(i)\land R(f,i,j)\land Q(r,k)
 \quad\Longrightarrow\quad i\equiv_r j .
$$

In words, when $f$ and $i$ both read blank at $k$, returning $i$ along $f$ keeps its reading at every reference contacting $k$. This asks for preservation only at those references. [Lean proves preservation on the whole row](probe/RHProbeRows.lean#L34) for a live silent $f$ using the test and the other returns. In particular [all points silent at this $k$ lie on one direction](probe/RHProbeGeometry.lean#L42) whenever there is such an $f$.

A noncontact and common readings give [the blank](probe/RHProbeGeometry.lean#L20). Compare a live row with that blank, then compare the resulting reference with the blank. This produces [reciprocal perpendicular directions](probe/RHProbeGeometry.lean#L60). Two rows off a common direction must have a [common contact](probe/RHProbeGeometry.lean#L79), since otherwise their common reading would be blank. These conclusions precede the unit law.

## What changed at the unit

Keep a self-contacting mark $e$. Let $f$ be silent at $e$, let $d$ contact both $e$ and $f$, and let $k$ contact $e$. Use the [intersection reading](diagonal/RHDiagCross.lean#L21) $C_k(a,b,z)$ from the previous test. Whenever $C_k(a,b,z)$ and $C_d(e,a,u)$ hold, require that both orders admit exactly the same final outputs $v$,

$$
 C_k(u,b,v)\quad\Longleftrightarrow\quad C_d(e,z,v).
$$

The previous test required the forward implication. The [forward proof](probe/RHProbeInputs.lean#L21) now uses that implication with a blank first input for transfer, and the reverse implication at $k=d$ for association. [The converse](probe/RHProbeNeeded.lean#L38) proves this equality for every admissible choice of references under the earlier conditions.

The [64-point example](AGREEMENT-EXAMPLE.md) explains why simply deleting uniqueness from the previous test fails. Its two orders disagree. The example leaves open whether the two-way law could suffice without the local blank test.

## Proof order and scope

1. [Construct the motions](probe/RHProbeInputs.lean#L56). The joint row and the blank cannot agree at any live reference in the exceptional four-row table. This excludes that alternative. The other alternative supplies a displacement and perpendicular output at every point and preservation of directional agreement in the form required for selection.
2. [Recover uniqueness](probe/RHProbeInputs.lean#L82) using the solution constructed from those motions. The forward construction does not appeal to this result.
3. [Compare with the original condition](probe/RHProbeCriterion.lean#L69). The archived statement also includes sign and axis naming conventions. [Select the two tables](probe/RHProbeClosure.lean#L47) with these conventions. [Recover the normalized tests from the partner](probe/RHProbeClosure.lean#L21). [A closed existence theorem](probe/RHProbeClosure.lean#L98) exhibits one instance. Existence of a model and recovery within that model do not imply that every evaluation satisfying the English principle passes these tests.

## Measurements

The [two-point calculation](probe/RHProbeMetricPairs.lean#L37) gives unique nonnegative algebraic values $C,S$ on the compact affine chart and on pairs in the open ball. They are symmetric in the two inputs. They obey $C^2+S^2=1$ on the compact chart and $C^2-S^2=1$ on the ball. $S=0$ exactly when the input rows agree, and $C=0$ exactly at signed incidence. The [membership proof](probe/RHProbeMeasurements.lean#L23) obtains this from the same marked input as selection. The axis naming convention makes uniqueness literal for scalar names.

This is a [partial internal comparison](verification/probe/measurements.tsv) for manuscript item 7. Identifying these quantities with functions of real geodesic distance on standard complex projective or hyperbolic space remains outside the result.

## Verification

All 26 new theorems report empty axiom lists. The [joint audit](verification/probe/totals.json) replayed 15,394 declarations in an empty Lean kernel environment, including two new generated pattern matches. It checked 12,233 complete theorem statements for recording. Recording a conditional theorem retains its hypotheses. The [input inventory](verification/probe/criterion.tsv) lists every definition reached by each main hypothesis. The normalized construction reaches nine definitions and the marked construction reaches twelve.

The [historical comparison](verification/probe/claims.tsv) lists 170 of 198 assertions with an internal comparison, including partial ones. Another 28 lack a mapping. An internal comparison is not certification of the full original assertion.

Run these commands in the package root to check the stored evidence, the proof dependencies and the separate finite example.

```sh
python3 -B audit/check_probe.py --inventory
python3 -B audit/test_probe.py
python3 -B audit/test_agreement_example.py
```

Omit `--inventory` to repeat the kernel replay with one monitored worker and a 9,536 MiB resident memory limit.
