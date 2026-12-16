# When the sentence is the datum itself

**Can the returned comparisons justify the condition that generated them?** For the [formal return datum](../prior/ReturnSingleInput.lean#L8), the answer is yes. The argument uses the structure of the comparisons. A single true reading would carry too little information.

The [fixed-table proof](../fold/FoldAdmission.lean#L106) works in both directions on the original points. The [recorded version](../fold/FoldClosure.lean#L74) recovers the input by reading the trial and fixed table. [Iteration](../fold/FoldHistory.lean#L71) keeps every answer on both faces and supplies another evaluation on the occupied rows. The [guide](../fold/README.md#repeated-evaluation-on-admitted-tables) explains the effect of repeated names.

## The statement and its instance

Write $D(Q)$ for the return condition on a relation $Q$. It specifies a frame and tests how contacts behave under movements. The closed existence sentence is

$$
P = \bigl(\exists (X : \mathrm{Type})\,(Q : X \to X \to \mathrm{Prop}),\ D(Q)\bigr).
$$

[The existence proof](../../work-intrinsic-return-one-contact/ReturnSingleLiteral.lean#L62) constructs one such relation without an outside hypothesis. A stronger question concerns that particular relation. Can we recover $D(Q)$ using what its own solution supplies?

## Recovering the original condition

[The criterion](../signed/SignedExactSelection.lean#L23) proves both directions of

$$
D(Q) \quad\Longleftrightarrow\quad
\exists e,K,L,\quad
\mathrm{Solution}(Q,e,K,L)\ \land\ \mathrm{DistinctAxis}(Q,e).
$$

The [solution condition](../../work-intrinsic-return-row-area/RowAreaReturn.lean#L45) says that one of the two faces has exactly the contacts of $Q$ and that the pair passes the observation test at an admissible mark on that face. The second condition says that a point on the scalar axis is uniquely identified by its contact row. The forward direction supplies both facts together. In the reverse direction both facts refer to the same relation and unit.

1. [Read the recorded geometry](../signed/SignedExactSingle.lean#L152). Set the independent extra statement $Z$ to True. The proof opens the two records, takes the solution from the [second clause of the geometry](../signed/SignedReport.lean#L32) and the scalar distinction from the accompanying statement, then applies the criterion backwards. It does not use the stored rule for reading records in that step.
2. [Read either face](../signed/SignedExactSelection.lean#L35). Each decoded relation satisfies the datum, with the same unit and the same ordered pair. The two relations need not be identical.
3. [Apply the observation rule again](../signed/SignedExactSelection.lean#L97). At that unit every candidate passes exactly when its first and second tables agree with $K$ and $L$ respectively at every entry.
4. [Include the rule for reading records](../signed/SignedExactCommon.lean#L33). A single constructed pair verifies the recovered statement, including that rule, through every finite sequence of recordings on either face. [A second closed theorem](../signed/SignedExactSingle.lean#L168) exhibits a two-layer record containing the geometry, the scalar distinction and the rule.

There is also a [one-table criterion](../signed/SignedExactSingle.lean#L41). The contacts must agree with $Q$, a row must give a constant unit, reconstruction must reproduce every entry, and the scalar names must be distinguishable. The [reconstruction](../signed/SignedRebuild.lean#L24) includes a chart test. The shorter English principle of exact repetition alone has yet to supply those conditions.

## Returning from either face

**What has to be preserved for a new evaluation to start?** The answer in the named formalization is the ordered pair, its unit and the ability to distinguish scalar names. The pair behaves as a fixed point when one decodes either face and evaluates again. The contact relation can change in that operation.

There are two ways into this calculation. Both existing entry theorems have zero parameters and zero hypotheses.

* [Start with a relation satisfying the datum](../../work-intrinsic-return-one-contact/ReturnSingleLiteral.lean#L62). The [joint selection theorem](../signed/SignedExactPowers.lean#L156) gives a single choice of the pair, the unit and the axis distinction. It fixes the scale and exponent of each face, even when they can vary separately.
* [Start with constructed geometry](../signed/SignedReport.lean#L650). Read the inner and outer records to obtain the geometry. Its second clause gives the solution pair. [Injectivity of the constructed contact rows](../../work-field-witness/ClaudeStart.lean#L68) supplies the distinction at the same unit. Apply [the criterion](../signed/SignedExactSelection.lean#L23) in reverse to recover the datum.

The [dependency audit](combined.py) counts 10,490 declarations along the first existence proof and 3,022 along the constructed geometry proof. The latter uses neither the named datum nor the first existence theorem. It does use the earlier edge condition. The proofs share 1,354 declarations, including the constructed scalar model. This explains why the two proofs can start separately. It gives no reason to equate arbitrary existential witnesses. The [incomparable examples](../signed/SignedExactAdmission.lean#L253) even disagree on the existence of a cube root of two.

### One step and every finite continuation

From a relation $R$ with current unit $i$, take **any** pair $U,V$ passing the observation rule. Choose one table. Use its contacts for the next relation and read the next unit $j$ from any constant row on that table. In particular, this instruction never tests $j=i$ or the datum on the next relation.

Take an initial solution $Q,e,K,L$ with distinguishable axis names. Write $R\simeq S$ for agreement on every pair of arguments. The reachable states are precisely

$$
\{(R,i)\mid i=e\ \land\ (R\simeq\mathrm{Links}(K)\ \lor\ R\simeq\mathrm{Links}(L))\}.
$$

Here is the argument using the previously checked results.

1. [The original relation](../signed/SignedFlipReturn.lean#L90) belongs to one of those classes.
2. From any member, [the observation test](../signed/SignedExactSelection.lean#L97) gives exactly the entries of $K,L$ in that order. [Passing to contacts](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticTables.lean#L58) preserves agreement. [Reading a constant row](../signed/SignedExactSelection.lean#L118) on either table gives precisely $e$. This proves closure under any finite sequence of steps.
3. Conversely, $K,L$ themselves pass at every such member. Choosing either face and its constant row reaches any member in one step, including the initial state. [Decoding](../signed/SignedExactSelection.lean#L35) gives the datum there and preserves the scalar distinction.

This is return by an available step. A trajectory could keep choosing the same face. The calculation does not prescribe an order, require growth of a realized record or force every trajectory to visit both faces.

[An existing example](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticModels.lean#L55) shows why the axis distinction matters. It has a row solution, so the ordered comparisons repeat uniquely. But it excludes every framed solution required by [the named criterion](../../work-intrinsic-return-one-contact/ReturnSingleLiteral.lean#L58). The full datum supplies the distinction jointly with the pair. It is needed when starting from a weaker row solution.

### One scale relation

The [source equation](../../work-intrinsic-return-complex-states/ReturnComplexStep.lean#L53) is $S(z,b,a)\iff (1+z)^3 b=a$, with the letters chosen here so that $b$ is the input. The compact reading fixes $b=1$ at $z=h$. The reverse reading fixes $a=1$ at $z=-h$. See the [calculation](../DATUM-IN-ENGLISH.md#which-equation-is-selected) for the pole and an example.

The earlier proof of the [unit section](../../work-intrinsic-return-complex-states/ReturnComplexStep.lean#L91) works on an enlarged space of comparison states and uses an unboundedness condition there. On the original rows, the checked [shift, reciprocal and face definitions](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticCubic.lean#L43) already provide the ingredients. Read the shifted cube $c$, then solve $cb=a$. Taking $b=1$ returns $c$ itself, which determines every other input by multiplication. Requiring $a=1$ fails precisely at $1+z=0$. Extending those rows to the larger space is a separate claim.

### Can reversing one scale recover all scalar names?

For the original row geometry, write $S(z,b,a)$ for $(1+z)^3b=a$. The letters denote point names. Two names may have identical contact rows. The [neutral calculation](../signed/next/SignedExactScale.lean#L21) gives

$$
S(0,b,a)\ \Longleftrightarrow\ \mathrm{SameRow}(a,b).
$$

Consequently a neutral evaluation returns exactly the input point for every scalar if and only if scalar names are distinguishable. No numerical scale is being chosen here. At zero displacement the coefficient is the recovered unit.

There is a test at *any* scalar displacement $z$. Suppose that whenever the same output $a$ can come from a scalar $b$ and from another input $b'$, then $b'=b$. This is a test on all inputs at one displacement. One sample of a numerical answer cannot establish it.

* If a second name has the same row as $b$, it gives the same output as $b$. Recovering the input forces the names to coincide.
* If the coefficient vanishes, zero and one both give zero. Recovery therefore excludes the pole.
* Conversely, cancellation by a live coefficient recovers the input row. Scalar distinction then recovers the point. Division by that coefficient produces an input for every scalar output.

This gives the [reverse criterion](../signed/next/SignedExactScale.lean#L101) and [existence of the inverse](../signed/next/SignedExactScale.lean#L118). On the compact face, the [unit column](../signed/next/SignedExactScale.lean#L75) supplies the shifted cube at every scalar $z$. The axis restriction matters because the column also contains nonscalar points.

One can now start at [a single reconstructed table](../signed/next/SignedExactScale.lean#L220) of either sign. Its contacts must match $Q$, the table must contain a constant row and reconstruction must give the same entries. At one position in its unit column, multiply by the returned coefficient and require that the result identify the input scalar. This last test is [equivalent to neutral return](../signed/next/SignedExactScale.lean#L189). In the forward proof the constant row always supplies such a position. The reverse proof recovers scalar distinction at the actual unit. This reformulates the condition. Uniqueness of the two output tables alone still leaves the duplicate-name example above.

The [recording theorem](../signed/next/SignedExactScale.lean#L241) then puts the very same test, the recovered datum and the verification rules into a record on the two faces. The [example](../signed/next/SignedExactScale.lean#L283) enters from constructed geometry. The geometric conditions in the reconstruction and Lean's inference rules retain their roles.

### Kernel verification

The [return module](../signed/next/SignedExactSentence.lean) and [scale module](../signed/next/SignedExactScale.lean) add 22 theorems and no global definitions. All passed [standalone kernel replay](../signed/standalone/sentence-receipt.json). The [inventory](sentence.tsv) gives each theorem's proposition arguments, the size of its dependency graph and selected steps used in the proof. None of the 22 uses any of the 405 arithmetic search and probe declarations. The [earlier dependency table](datum.tsv) tracks the original paths.

The new [geometry entry](../signed/next/SignedExactSentence.lean#L246) uses 3,024 declarations, including itself. Its proof uses neither the named datum nor the original existence theorem. The [scale model](../signed/next/SignedExactScale.lean#L283) uses 5,002 declarations and has no parameters or hypotheses. The [scale criterion](../signed/next/SignedExactScale.lean#L220) is an equivalence for a given relation. Its proof uses 3,173 declarations and has no proposition arguments.

* [Scale relation](../signed/next/SignedExactSentence.lean#L143), [arbitrary finite restart](../signed/next/SignedExactSentence.lean#L194), [entry through the constructed geometry](../signed/next/SignedExactSentence.lean#L246) and [the limit of comparison alone](../signed/next/SignedExactSentence.lean#L293) formalize the arguments above.
* [One table](../signed/next/SignedExactSentence.lean#L90) starts with a record of whole comparison and the reflected column test. The target includes the rule for reading what has been recorded. [A stage](../signed/next/SignedExactSentence.lean#L256) in a specified chain recovers the starting tests and all other stages. [The model](../signed/next/SignedExactSentence.lean#L281) starts through the second entry proof.
* [Restriction to a line](../signed/next/SignedExactSentence.lean#L21) keeps the line and admits every other point on evidence of a proposition $Z$. A full return on the restriction supplies two nonaligned points. They cannot both belong to the old line, so the construction recovers $Z$. The short local test only recovers $\neg\neg Z$. The proof uses $Z$ to define the restriction and gives no procedure to decide it. [Inclusion of restrictions](../signed/next/SignedExactSentence.lean#L59) expresses implication.

Run `python3 -B paths/sentence.py` from the parent directory to validate the [expanded counts](expanded-totals.tsv), [96 additional declarations](extensions.tsv) and proof dependencies against both receipts. The command checks that every previously reported dependency and classified binder is unchanged. To repeat the standalone Lean run, use `python3 -B signed/verify_bridge.py --run --sentence`. The new receipt is separate from the original.

## How much reconstruction is needed?

The [one-entry criterion](../fold/FoldUnit.lean#L51) retains the contacts, the constant unit row and exact scalar names under multiplication by that unit. It asks the geometric reconstruction to reproduce the unit once at the blank. The [proof](../fold/FoldUnit.lean#L21) recovers the ordered pair and the fixed point property of the reconstructed table.

On the [restrictions associated with arithmetic searches](../fold/README.md), even the shorter local test gives the neutral action on scalars. A positive reconstructed answer at the blank is equivalent to existence of a checked proof. This separates the two uses of the unit.

## What is carried by a truth reading?

[The recording theorem](../signed/SignedExactBits.lean#L63) takes a proposition and its proof. [Reading a specified record](../../work-intrinsic-return-closure/ReturnPureRecords.lean#L262) recovers the proposition. The kernel checked both readings for every theorem in the replay, including the proof of $P$, the criterion and the [reading rule](../signed/SignedExactCommon.lean#L24) itself.

For $P$ the [kernel check](../signed/bridge-check.txt) specializes the rule to the following arguments.

```lean
hs_exact_register
  (∃ (X : Type) (Q : X → X → Prop), Concise.ContactInput.datum Q)
  sgl_exists
```

The result applies to any solution and any chain of records of that precise sentence. The same check applies to the recording rule itself. It uses an existing proof of each statement.

For a concrete limit, compare $P$ with True. They imply each other because $P$ has been proved. [The profile theorem](../signed/SignedExactLogic.lean#L20) says they therefore give exactly the same possible truth readings across the two faces. An anonymous truth reading cannot identify which sentence was written. The geometry supplies the information used to reconstruct $D(Q)$. The proof still uses Lean's rules of inference.

## Why arithmetic proof search is separate

[The two search propositions](../core/SearchCore.lean#L1798) ask whether every true closed formula in a [language of natural numbers](../core/SearchCore.lean#L67) has a finite proof accepted by a particular checker. The first describes eligibility mathematically and the second runs Boolean checks for it. Lean proves the two questions equivalent. The datum quantifies over relations and motions, and the existence sentence also quantifies over a type. There is no translation of that sentence into this arithmetic syntax in the argument.

The [dependency table](datum.tsv) follows the proof and definition bodies in the saved replay. The search column counts explicit declarations from the arithmetic and probe modules in each dependency graph. Every count is zero. The definitions of the solution, scalar distinction, geometry and record contain no reference to the named datum, even transitively. This checks a dependency claim. The mathematical equivalence comes from the proofs above.

Run `python3 -B paths/combined.py` from the parent directory to compare the table with the saved kernel evidence. This check does not launch Lean.
