# Which signed values must two orders share?

[Hilbert–Pólya plan](../hilbert-polya/README.md) · [Premise audit](PREMISES.md) · [Public theorem](HCReturn.lean#L38)

**Research checkpoint, 2026-12-19.** The following describes the proposed Lean development. See [verification](#verification) for the boundary of the checks completed before changing goals.

The [previous result](../hp-scale/README.md) compares observers at one common signed value. It leaves open what happens to a sum of such observers. It also starts with the same value on both sides. Here we can remove that second requirement from the proposed comparison.

**A finite family on the source can be carried into the target midpoint family preserving every pairing and one step if and only if each of its signed values occurs in the target.** The image can be smaller than the target. Equality of scalar readings means agreement of comparison rows throughout.

At a nonzero prime power the original walk tests this condition on every recovered order of every associate. In particular a value with vanishing trace at the prime occurs at exactly the odd repetition counts. The proof uses the internal successor and doubling relations.

## Why the same signs are necessary

Take a finite list $S$ of distinct signed rows with actual eigenpairs on the source. Start with its [span](HCSum.lean#L33), defined by pairing to zero against every member of the midpoint family that misses all listed lines. The [candidate relation](HCCarry.lean#L34) must cover this span and land somewhere in the other midpoint family. It preserves mixed pairings and must match the next column for each source step. There is no target list, formula for the image or assumption of linearity or surjectivity in this test.

Take a source eigenpair $U,V$ at $h$ with matched step $U',V'$. For any matched $Y,Y'$ the old equation and the mixed pairings give

$$
\langle V',Y'\rangle=\langle V,Y\rangle
=h\langle U,Y\rangle=h\langle U',Y'\rangle .
$$

The input remains live because its square is preserved. This only tests $Y'$ in the image. But the image includes $U'$ and $V'$. The [earlier proof using these two tests](../hp-midpoint/HMRestrict.lean#L77) gives the equation against every observer. Thus [each signed value survives](HCCarry.lean#L51), even for an arbitrary comparison with a proper image. Checking two steps alone would lose the distinction between $h$ and $-h$.

## How the comparison is constructed

1. [Measure one line](HCRead.lean#L44) by matching all pairings there and reading the resulting column at the original midpoint. This determines a row even for a zero component. Distinct signed rows are perpendicular.
2. [Build one actual column](HCSum.lean#L141) from any aligned, row-unique readings by the old finite sum induction. Its pairing against every valid test is the sum of the separate pairings. Each prescribed reading is recovered by testing its own line.
3. [Split an arbitrary column](HCGram.lean#L82) into the unique observed projection and a perpendicular remainder. [Expansion](HCGram.lean#L34) by one's own readings is equivalent to membership in the span. [The Gram formula](HCGram.lean#L60) sums the old line pairings even when the second column is arbitrary in the midpoint family.
4. [Restrict the existing step](HCAction.lean#L32). Its output stays in the span and acts by $h$ on each reading at $h$. The [restricted graph](HCFamily.lean#L33) equals its internal adjoint test. Its eigenpairs are exactly the old ones with value in $S$ up to rows. This is an algebraic statement about tested columns.
5. If the target has those rows, use the [positive comparison](HCLink.lean#L34) on each line and reconstruct a target column. [Mixed pairings and the successor law](HCBridge.lean#L34) follow separately. On the two spans the match is reversible, is unique up to the weighted observation equality and [composes through a third order](HCLink.lean#L119). The positive orientation is an extra criterion for this choice. [Necessity](HCCarry.lean#L73) uses no orientation.

## The arithmetic test and the lost mass

For an aligned $h$ set $d=ih$. The [walk comparison](HCSelect.lean#L35) starts from a trace at $p^a$ and a separately chosen order of an associate. The two diagonal rows of its walk must agree with those at the power by [prime-power uniqueness](../hp-prime/HJUnique.lean#L32). Conversely, starting from the eigenpair gives the diagonal walk on that order. The previously proved existence of a walk at the power supplies the reverse comparison. This proves

$$
\operatorname{ProbeTrace}(ih,p^a,0)
\quad\Longleftrightarrow\quad
\text{the order has an eigenpair at }h.
$$

[Testing a list](HCSelect.lean#L63) therefore requires no supplied target eigenvectors. The [odd-count test](HCSelect.lean#L88) uses the additional condition of a trace zero at the prime. Neither result assumes that all roots of a finite polynomial are names in the datum.

For a separate test, let $U$ be any source column in the midpoint family. Ask for a target column $U'$ in the **listed target span** that matches the positive transfers of the measured readings. [Such a trial always exists](HCNorm.lean#L34). Write $T$ for the perpendicular part of $U$. [Testing the same columns](HCNorm.lean#L56) gives

$$
\langle U,U\rangle=\langle U',U'\rangle+\langle T,T\rangle,\qquad
\langle U,U\rangle=\langle U',U'\rangle
\quad\Longleftrightarrow\quad U\text{ belongs to the listed span}.
$$

At repetition count $a$, [the earlier mass test](../hp-residual/README.md) turns this into a count. The midpoint belongs to the span, the span is the whole source family, and every source column admits such a norm-preserving trial [under exactly the same condition](HCWhole.lean#L37), $k=2a$ for $k$ listed signed values.

The [closed example](HCExample.lean#L35) uses $p=1+i$ and $p^7$. The same two names with $h^2=3$ and opposite signs exhaust the first family. They leave $6/7$ of the squared norm of the seventh midpoint in a remainder with a further independent step. The two selected spans compare in both directions. The test on **all** inputs with images confined to those spans passes from first to seventh and fails in reverse. The asymmetry comes from which inputs and outputs are allowed. This example gives no general irreversibility law for logic.

## What remains

What happens if a comparison must act on the entire perpendicular family too, with no prescription of its target readings? An extension must satisfy the mixed tests between old and new columns and the same one-step law. A failure at a single tested column would exclude that extension.

There is a separate obstacle to keeping every shared mode. The [ordinary-coordinate estimate already recorded in this project](../zeta-axis/IDENTIFICATION.md#L72) excludes $|2s-1|^2=3$ at a zeta zero. This observation is outside the proof. The common pair persists through every odd repetition, so persistence alone cannot select the desired spectrum. The analytic domain, completion, self-adjointness, discreteness and independent arithmetic comparison with multiplicities remain open. The finite $h$ uses twice the target normalization.

## Verification

The guarded incremental build passed through [HCBridge](HCBridge.lean), including the column split, the expansion of the pairing and the step comparison. The next module, [HCNorm](HCNorm.lean), reported an unused parameter under warnings-as-errors. The parameter has been removed. That correction and the remaining files await replay. All four coordinate checks passed. There is no full kernel ledger for this draft. The last independently replayed result is the [single-line comparison](../hp-scale/README.md#verification).

The [checker](check_family.py) requires a fresh replay before accepting a new ledger. The [controls](test_family.py) exercise the same proof dependency tests on mutated data. The [coordinate tests](test_coordinates.py) also try changes of phase and a sign-mixing comparison that preserves the pairings and the squared action but fails the one-step law.

Run from the RH copy with the [prepared compiler and archive](../polarization/README.md#verification).

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-family/check_family.py --build HCReturn.lean
python3 -B hp-family/check_family.py --replay
python3 -B hp-family/check_family.py --inventory
python3 -B hp-family/test_family.py
python3 -B hp-family/test_coordinates.py
```
