# Internal abc from a unit gap and a common column

[Public theorem](Conclusion.lean#L85) · [Full conclusion](Conclusion.lean#L64) · [Example at nine](Nine.lean#L288) · [Audit](audit/README.md)

Can the same unit gap, tested in three images, reveal the radical of $abc$? **Yes.** For positive coprime counts $a,b$ with $a+b=c$, the least positive multiplier whose repeated action passes all three tests is the radical. Lean proves this agrees with counting each prime appearing in $abc$ once.

The second result connects that test to the original relation $Q$. At each positive index $k$, collect the sums $c$ for which the radical is unusually small, in the precise sense below. The internal uniform abc inequality holds exactly when, for each $k$, **some column of $Q$ meets the counts and every selected image**. The column may depend on $k$, and the proof makes no uniqueness claim. Such a column supplies a positive common multiple of all selected heights and hence a bound on them.

The proof constructs a witness through every fixed cutoff. **Whether one witness works across all cutoffs remains open.** The equivalences concern counts recovered inside each realization. A transfer to the usual natural numbers and the classical $\varepsilon$ formulation is outside this package.

## Reading the Lean

Start at [`abc_return`](Conclusion.lean#L85). Its inputs match the bundled [`polar_select`](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/polarization/RHPolarSelection.lean#L46) exactly. There is a type $X$ of names and a binary relation $Q$ on it. The datum requires one positive entry, the return equation for entries and the return equation for local readings. A row lists which names a given name contacts. A column fixes the second argument of $Q$.

The proof obtains a unit and works at **every** $e$ with $Q(e,e)$. At [lines 93–104](Conclusion.lean#L93) it extracts the solution, then the origin $o$ and frame $w$ through `rax_solution_iff` and `au_criterion`. This supplies the hypothesis `w` in the intermediate lemmas. It proves `AbcResult` before applying `hs_member_rule` to record it. The [closed model](Conclusion.lean#L108) separately shows the starting conditions can be realized.

| Lean expression | How to read it |
| --- | --- |
| `SameRow Q x y` | $x$ and $y$ have identical contact answers. Distinct names can represent the same row. |
| `rc_count Q e o x` | $x$ belongs to every collection containing the blank row $o$ and closed under adding $e$. A positive count has a different row from $o$. |
| `IntrinsicSum`, `am_mul`, `rpow_at` | Addition, multiplication and repeated multiplication expressed as relations on the same names. |
| `Within`, `Smaller` | A count can be added to reach the second row from the first. For `Smaller` the added count must be positive. |
| `AbcImage Q e o a I` | $I$ contains precisely the rows reached by moving the counts with a paired motion that sends $e$ to $a$. |
| `Turn Q e o i` | The square of $i$ added to the unit gives the blank row. |

## How three images recover the radical

If a paired motion takes the unit to $a$, which rows occur as the moved counts? The [image definition](UnitGap.lean#L220) uses only that motion and the counts. [The proof](UnitGap.lean#L228) identifies its members as exactly the multiples of $a$.

| Question about the same rows | What the proof forces |
| --- | --- |
| Which proper count images have no intermediate image? | [Exactly the prime images](CountImages.lean#L426). |
| What happens if a motion takes another prime step? | [A tally](Multiplicity.lean#L44) can follow the motion and register either each step or just the steps at one prime. Existence, agreement and order are proved in the same module. |
| Which image is the intersection of all immediate images containing a positive count $n$? | [One generator up to rows](Radical.lean#L153) occurs for every positive $n$. Its [independent multiplicity reading](Radical.lean#L168) is one copy of each prime present, even when a prime occurs many times. This is the radical. |
| For positive coprime $a,b$ with $c=a+b$, can their three images find this same generator for $abc$? | [The least positive multiplier](UnitGap.lean#L361) whose power passes the three image tests for a unit-gap pair is exactly that generator. [An exponent works for all successful bases](UnitGap.lean#L384) exactly when it bounds every prime multiplicity in $abc$. |

The tally lemmas quantify over a weight on prime steps. [The hit weight](Multiplicity.lean#L182) is proved for each tested prime and [the length weight](Multiplicity.lean#L195) is proved for all steps. These supply the two uses of the general tally. The length bounds the number of iterations needed to recognize the multiplier.

Take positive coprime $a,b$ and $c=a+b$. Fix counts $p,q$ with $aq$ and $bp$ one unit apart. [Adding $ap$ to both](UnitGap.lean#L127) gives $a(p+q)$ and $cp$, so $p+q$ carries the same gap into the third comparison. [Scale the three counts](UnitGap.lean#L160) by $m$. The original gap was one. The scaled gap is $m$. Lean proves the following [equivalence for the three image tests](UnitGap.lean#L179).

$$
a\mid mp\quad\land\quad b\mid mq\quad\land\quad c\mid m(p+q)
\quad\Longleftrightarrow\quad abc\mid m.
$$

Why does this work? Each test detects whether the corresponding count divides the scaled gap. The three counts $a,b,c$ are pairwise coprime, so their product divides $m$ exactly when all three tests pass. Putting $m=s^j$ gives [the radical test](UnitGap.lean#L346) for any count $s$.

$$
(\exists j,\ abc\mid s^j)\quad\Longleftrightarrow\quad \operatorname{rad}(abc)\mid s.
$$

The unit gap is itself a test for coprimality. [`count_coprime_bezout`](Multiplicity.lean#L361) proves both directions. Every successful probe contains the two multiples witnessing that gap. [`abc_reaches_coprime`](Height.lean#L20) needs only those multiples to obtain coprimality. This explains how coprimality enters the selection without an extra hypothesis.

### One example, two exponents

[Lean constructs $1+8=9$](Nine.lean#L288), [identifies the radical of $72$ as $6$](Nine.lean#L164) and [proves $6^6<9^5$](Nine.lean#L259). Thus the selection at $k=5$ is inhabited in the general theorem. This example uses the recovered count operations.

For a numerical illustration of the [probe](UnitGap.lean#L160), choose $p=1,q=7$. Then $aq=7$ and $bp=8$ differ by one. Applying $6^3=216$ to $p,q,p+q$ gives $216,1512,1728$, multiples of $1,8,9$ respectively. The exponent $3$ witnesses a successful iterate. The index $5$ specifies the height comparison. These probe coordinates illustrate the general result. The Lean proof at nine uses the radical equivalence.

## What the uniform comparison requires

[`AbcEarlyHeight`](Height.lean#L30) selects $c$ if a positive decomposition $c=a+b$ and a positive multiplier $s$ pass the iterated gap test with $s^{k+1}<c^k$. The definition uses the three images directly. [`abc_common_height`](Height.lean#L41) proves both directions of the following description of the selected heights $S_k$.

$$
c\in S_k \quad\Longleftrightarrow\quad
\text{some positive coprime }a,b\text{ satisfy }a+b=c\text{ and }\operatorname{rad}(abc)^{k+1}<c^k.
$$

For the forward direction the recovered radical divides $s$, so it also satisfies the strict comparison. For the reverse direction the radical itself passes the test.

For fixed $Q,e,o$, [`AbcUniform`](Radical.lean#L294) asks whether for every positive $k$ a positive count $d$ can be chosen **before** the triple, so that $c^k\le d\,\operatorname{rad}(abc)^{k+1}$ for all positive coprime $a,b$ with $a+b=c$. These exponents specify the question. The proof [constructs its readings](Radical.lean#L277) for each eligible triple, index and proposed coefficient.

For fixed positive $k$ the following four conditions are equivalent. The [bound and column equivalence](Column.lean#L148) works for any selection of positive counts.

| Condition | Why the equivalence holds |
| --- | --- |
| $S_k$ has a positive upper bound. | [Multiplying through the successive counts](CountImages.lean#L369) up to the bound gives a positive common multiple. Every positive common multiple bounds its positive divisors. |
| All heights in $S_k$ divide one positive count $u$. | A column meeting $u$ meets every selected image. Conversely, [any count rows meeting that column agree](Column.lean#L120), even when the incident names differ. |
| [A column](Column.lean#L113) meets the counts and every image of each height in $S_k$. | Take its incident count as input $x$. Every selected height divides $x^2$. In reverse, the square supplies the common multiple and hence a column. [Lean proves both directions.](Height.lean#L104) |
| One positive $x$ works for every turn and every selected image. | [Each permitted turn](Column.lean#L191) admits a motion. The motion may depend on the turn. The output row is always $1+x^2$, so its gap from the unit is the same square. The test asks whether this gap lies in every selected image. |

The equivalence with `AbcUniform` uses **all** positive indices together. A bound $u$ for $S_k$ gives [the coefficient $u^k$](Column.lean#L83). In reverse, take [the uniform coefficient $d$ at index $2k+1$](Column.lean#L54). Writing $r=\operatorname{rad}(abc)$ for a selected decomposition gives

$$
c^{2k+1}\le d\,r^{2k+2}< d\,c^{2k}.
$$

Thus $d$ bounds $S_k$. This change of index explains why the equivalence is stated for the whole family.

### Where the proof stops

[The cutoff theorem](Height.lean#L130) works for **any** selection of heights. For every $H$ it supplies an input $x_H$ covering the selected heights through $H$. To establish uniformity one must choose $x$ before $H$, or equivalently [prove that after some cutoff every surviving column continues to work](Column.lean#L164).

To see why the distinction matters, consider all positive counts. Every cutoff still has a witness. A proposed global column with incident count $u$ would require $u+1$ to divide $u$. This illustrates the quantifier issue. To refute the abc statement itself would require an admissible realization with **the actual $S_k$** unbounded at a fixed positive index.

## Verification

From this directory, the first two commands check the saved inventory and run the tests. The next two let you read definitions and statements without a compiler or a repository checkout. The final command rebuilds and replays the proof with the pinned Lean compiler. The script creates `Basis` from the bundled proof terms, so this is also the entry point for a clean build.

```sh
python3 -B check.py
python3 -B test_check.py
python3 -B check.py --show SameRow rc_count IntrinsicSum am_mul rpow_at Within Smaller RH.Turn
python3 -B check.py --show AbcEarlyHeight abc_reaches_coprime AbcColumnUnit AbcResult
python3 -B check.py --replay
```

In a checkout of main, `python3 -B check.py --compare-main` also compares the saved statements and dependencies with the reciprocal, adjoint and particle packages. This check reads their inventories separately. The abc proof never imports those packages.

[The verification notes](audit/README.md) give the trust boundary and provenance. The replay uses Lean 4.29.1, the shared process lock, a 9,536 MiB allocation limit and a sampled resident memory guard at the same threshold. The default executable is `~/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean`. Set `MODULAR_LEAN` for a byte-identical executable elsewhere. The compiler fingerprint and binary proof format restrict portability. For an additional comparison with the original datum lock, pass `--reference` followed by the path to the `concise-ch2-cp2-rh` directory at the published abc revision. A saved-data check alone does not recheck the proof terms.

| Verified result | Reachable declarations | Theorem statements | Extra generated recursors |
| --- | ---: | ---: | ---: |
| General result in an empty kernel | 3,454 | 2,858 | 13 |
| Full closure including the closed example | 6,712 | 5,303 | 58 |

The fresh replay reproduced the ledger byte for byte and rejected a corrupted public proof. After kernel checking, the [replay driver](audit/Replay.lean#L192) compared all three input domains directly with the bundled selection theorem. The reference comparison checked the original source hashes, selection graph, all inherited theorem binder records and direct dependencies. All 18 package tests passed. They include changes to the datum, extra arguments, unproved helpers, native arithmetic, surplus declarations, mathematical library imports and a model used as a premise.

The general result uses 159 of the 160 local declarations. The [audit breakdown](audit/README.md#reading-the-dependency-counts) lists the remaining inherited dependencies. The last local declaration is the closed example itself. No new host rule, arithmetic library or project primitive is used. The general proof uses the inherited logic and quantification over predicates. Only the separate example reaches the predecessor field construction using `Nat`. Full independence from Lean remains open.
