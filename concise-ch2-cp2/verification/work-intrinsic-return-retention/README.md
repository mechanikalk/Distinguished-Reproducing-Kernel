# When the two kernels are selected

[Selection proof](ReturnKeepLoop.lean#L48) · [Independent runs](ReturnKeepCompare.lean#L43) · [Examples](ReturnKeepModels.lean#L39) · [Proof inventory](keep-inventory.md) · [Expanded inputs](keep-inputs.md)

## Result

A table \(K(x,y,z)\) says that the cell \((x,y)\) can emit the label \(z\). The initial table may have missing or multiple answers. A directed edge occurs when an answer indexes a constant row. Write \(Q_K\) for the links obtained by accepting edges in either direction. The [starting condition](ReturnKeepLoop.lean#L42) is

\[
  K \xrightarrow{\mathrm{FullReply}} L
  \xrightarrow{\mathrm{FullReply}} A,\qquad Q_K=Q_L=Q_A.
\]

Equality of relations here means pointwise logical equivalence. There is no given system of coordinates, marked point, scalar field, kernel sign, exponent or candidate family list in this condition. The reply rule itself contains geometric tests, described below.

* [The first reply](ReturnKeepRaw.lean#L69) has exactly one output per cell and one constant row. Its row index \(o\) and output \(e\) become the origin and the unit. The proof recovers a second direction \(f\) and proves **Start** for \(Q_K,e,f,o\).
* [Every possible full reply to that first reply](ReturnKeepLoop.lean#L48) agrees with \(A\), including output labels. It is a whole comparison and equals the compact cubic. Applying the earlier row operation \(S\) to \(A\) gives its reciprocal partner. In terms of the recovered pairing \(h\) and unit \(1=e\), the two formulas are

\[
  A(x,y)=(1+h(x,y))^3,\qquad
  S(A)(x,y)=\frac{1}{(1-h(x,y))^3}.
\]

The second expression applies off the pole. The extended algebraic table uses zero when \(h=1\). The analytic CH² ball avoids the pole. The row operation and a full reply are distinct. A further full reply preserves \(A\). Applying \(S\) twice returns \(A\). The predecessor's **sh_select** also tests independent natural exponents at an interior pair and proves that both must equal three. Its source is ReturnShiftSelection.lean in the [pinned archive](ReturnShift.zip).

* The same \(e\) is the unique unit across every finite continuation from \(A\). Equal-argument spread and quadrance on links read this value. A finite nonempty batch gains a fresh observation while preserving its previous observations. This concerns observed portions of a stable table.
* [Independent routes](ReturnKeepCompare.lean#L43) may choose different starting tables, initial marks, axes and replies. For the same incidence on the same set of labels, their final kernel pairs agree pointwise **if and only if** one diagonal spread reading from each final compact table agrees. The two measurement points can be different. [For a common partial function](ReturnKeepCompare.lean#L65), the two pairs necessarily agree. Missing entries are allowed. The origin is pinned by incidence, and the starting cell \((o,o)\) cannot emit two different units.

For arbitrary multivalued inputs the proof does not assert \(K=L\) or \(L=A\). If both steps retain all old answers and introduce no new links, [the first reply already agrees with the second](ReturnKeepConverge.lean#L75).

## What the reply rule contributes

**FullReply** first finds a constant row and an origin, checks which paired motions reach the unit axis, requires that every point can be moved into alignment, and tests a stable exchange of the two directions. A joint reading must exist. It uses a scan of the paired motions, a stopping test, two simultaneous tracks in a grid and closure under the permitted variations. These constraints encode substantial geometry. [All 52 project definitions](keep-inputs.md) reachable from the starting condition are displayed, together with four structures, their constructors and the underlying logical declarations.

The proof uses the constraints together. The second reply needs a constant row in the first. [This supplies the expansion](ReturnKeepExpand.lean#L73) when incidence is preserved. Labels with identical use have [the same incidence rows](ReturnKeepForward.lean#L67). Applying this at the constant row [pins its output](ReturnKeepForward.lean#L76). That yields [commutativity and single-valuedness](ReturnKeepStops.lean#L60). A later trial can [choose a different second direction](ReturnKeepReframe.lean#L41). Its [readout](ReturnKeepRead.lean#L42) gives the same cubic. The [equivalence with the earlier geometric base](ReturnKeepLoop.lean#L86) holds after existentially quantifying the marks.

## How much of the starting table can be erased

Keep just the incidence labels and one constant row, using the [sparse relation](ReturnKeepSeed.lean#L40)

\[
 S_0(x,y,z)\ \Longleftrightarrow\
 (Q(x,y)\land z=o)\ \lor\ (x=o\land z=e).
\]

Even [full probe preservation fails](ReturnKeepSeedRows.lean#L58) for this sparse input. Nonetheless, [every returning compact table can be recovered](ReturnKeepCore.lean#L72) from this part of itself. The [first extension is strict](ReturnKeepFill.lean#L83), since the previously empty cell \((e,e)\) is filled.

For this seed the geometric base has two equivalent tests. One can use [two replies preserving incidence](ReturnKeepFree.lean#L82), or [one such reply with a unique diagonal spread reading at the origin](ReturnKeepFixed.lean#L42). The value of this reading is unspecified. Once either test holds, [every full reply to the seed](ReturnKeepFixed.lean#L61) has the compact formula and strictly extends the seed. This is a reconstruction theorem with a marked seed. The earlier result for arbitrary tables uses no supplied marks.

## Why analytic selection remains open

The project has three distinct questions.

1. **Does the full rule force the formulas?** Yes, under the two incidence recurrences. The geometric tests are substantive. In the pinned predecessor, **sh_model** in ReturnShiftModels.lean gives a two-cycle of the row operation with the same quadrance and spread readings as a genuine returning table. Neither compressed table is a whole comparison. Thus agreement of those measurements through this cycle alone does not certify the original output labels. This example does not satisfy the full comparison requirement.
2. **Does this also force the stronger return sentence?** [An exact test](ReturnKeepCore.lean#L39) on the final comparison remains. For every cell with output \(d\), find a pair \((a,b)\) whose forward and reverse outputs \(s,t\) satisfy \(A(s,t)=A(d,e)\). Diagonal cells must admit \(a=b\). This is the additional condition **ptl_cells**. [A proved example](ReturnKeepModels.lean#L53) has both kernels, exact double application of the row operation and a unique consistent unit while failing this condition.
3. **Does the stronger return sentence select the full analytic complex spaces?** [Another proved example](ReturnKeepModels.lean#L39) satisfies even that sentence and has a surjection from the natural numbers onto its points. This leaves open a derivation of the required completion and its uniqueness. The example is compatible with a later completion construction.

[Finite-depth recording](ReturnKeepCore.lean#L54) puts the recurrence, both kernel identifications, the chart, point logic and the test for the stronger sentence into the solution, along with the rule for reading records back. Recording a conditional theorem preserves its hypotheses.

## Verification

Lean 4.29.1 checked 91 theorems and four definitions across 31 modules. All 95 axiom lists are empty. The [kernel log](keep-replay.log) records 8,147 submitted declarations, including 6,160 proofs, plus 102 generated recursors. In total, the kernel checked 8,249 declarations at trust level zero and rejected a deliberately corrupted proof. Each submitted proof passed the project's recording checks. Repeating the replay in a fresh directory with the same toolchain and compiled parent modules gave byte-identical [combined input](keep-input.txt), log and [audit](keep-audit.json).

The audit excludes Mathlib, opaque declarations, quotient primitives, placeholders, propositional extensionality, classical choice and quotient soundness from these proof dependencies. The abstract results reach 5,908 declarations and exclude the concrete field models. The starting condition alone reaches 74 declarations. Its full dependency list excludes both signed formulas, the shift operation, the stronger return sentence and the chart recovery theorems.

The historical [ledger](keep-history.json) still counts 4,908 of 7,343 statements, leaving 2,435 outstanding. The new results were not counted as replacements.

Check the package, source hashes, statement inventory and pinned predecessor archives offline with

~~~sh
python3 -B check_keep.py
~~~

To run a new kernel replay with the local Lean installation and compiled parent modules in [lean_path.txt](lean_path.txt), use

~~~sh
ulimit -s 65520
python3 -B replay_keep.py
~~~

The local modules are used to elaborate the combined input. The replay resubmits the transitive proof dependencies to an initially empty kernel environment. This checks the proofs relative to Lean's type theory and kernel. The offline checker verifies the saved evidence separately.
