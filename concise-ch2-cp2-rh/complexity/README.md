# Complexity from the return datum

The question is whether P and NP agree internally. The first result concerns
**one binary observation of a witness**. The general question is open.

[complexity_return](SectorReturn.lean) starts from exactly the carrier, the
relation and the input of [polar_select](../polarization/RHPolarSelection.lean).
For every unit it derives two distinguishable answers, decides every permitted
probe, and proves the following claims before recording them in the same
solution. [complexity_model](SectorReturn.lean) instantiates that theorem from
the existing existence proof.

## What has been decided

Write \(b(x)\) for the proposition that the original row of \(x\) has a
contact. The selected partner supplies the equivalent test
\(\exists t,\ \mathrm{Links}(L,x,t)\). A positive unit \(e\) and an origin
\(o\) realize the two different answers. Decidability comes from
[polar_local](../polarization/RHPolarLocal.lean), without an equality test
on names or an enumeration of the carrier.

| Question | Result | Proof |
| --- | --- | --- |
| Can an arbitrary verifier using this witness port supply a valid answer on each yes input? | Yes, within the same probe budget. | [Selection](SectorChoice.lean) |
| Can it decide whether a witness exists? | Yes, with budget at most twice the verifier budget. | [Existential projection](SectorDecision.lean) |
| Does a decision diagram give an existential verifier? | Yes, with one extra probe and no accepting witness on a no input. | [Certificate](SectorDecision.lean) |
| What does checking a prescribed bit cost? | Budget \(c+1\) suffices exactly when construction fits in \(c\). Zero probes never suffice to verify this graph. | [Exact bound](SectorGraphLaw.lean) |
| Are the corresponding classes equal at polynomial probe cost? | For all families, \(\mathrm{SectorP}\leftrightarrow\mathrm{SectorNP}_1\) and \(\mathrm{SectorP}\leftrightarrow\mathrm{SectorGraphLow}\). | [Families](SectorFamilies.lean) |

For a general verifier, any two witnesses with the same reading give the
same verdict. This follows by induction on its branches. The existential
question therefore reduces to the two restrictions obtained by fixing the
witness at \(e\) and at \(o\). For selection, test the first restriction.
If it fails but a valid witness exists, that witness must give the second
reading. This proves selection even when many different names are valid.

For a prescribed output predicate \(A\), the graph is
\(b(y)\leftrightarrow A(x)\). Every input has a valid output name, including
when the requested bit is negative. Appending a witness comparison to each
leaf proves the upper bound. For the reverse bound, [pruning](SectorDepth.lean)
saves a probe wherever the two witness answers differ. At an input branch
the argument descends to both children. At a witness branch it fixes the
positive answer. The difference set for a graph contains every input.
This proof allows repeated probes and arbitrary interleaving. It does not
assume a minimizer exists.

The example at size \(n\) reads coordinate \(n\). The two constant inputs
with every coordinate equal to \(o\) or \(e\) force opposite answers.
Construction takes one probe and verification of its graph takes two.
Both smaller budgets are excluded by the general proof.

## Definitions and proof boundary

The guide is [Determining Algorithmic Complexity, sections 2–6](../../papers/determining-algorithmic-complexity/tex/main.tex#L113).
The formal definitions specify a restricted class of observations. They do
not assert that the datum selects a unique model of computation.

* [SectorTree](SectorTree.lean) is the least family closed under constant
  leaves and probes. The cost is worst-case probe depth. A leaf can have
  unused budget. A branch increments the common child bound by the unit
  using the recovered sum. One probe counts a row-occupancy test, including
  its branching. No time for finding a contact is inferred from the count.
* For a coordinate type \(I\) an input assigns rows to its coordinates.
  A constructor can read input coordinates. A verifier can additionally
  read the supplied row. Any number of probes of that row gives only one
  independent bit. Every diagram has a finite tree of probes. The ambient
  input need not be finite. These are universal variables in the result.
* [SectorPoly](SectorScale.lean) generates cost bounds from count constants,
  the size variable, sums and products. The proof establishes totality and
  uniqueness up to row equality on all internal counts. One polynomial
  bounds the entire family. A diagram can depend on size and must work for
  every input at that size. Size is a count index, with no claim about the
  length of an external encoding or the uniformity of the diagrams.
* The selection, decision and prescribed-graph statements have different
  quantifiers. Producing one valid witness alone gives no proof that all
  other valid witnesses can be recognized. The equality for existential
  decision uses a verifier that the proof constructs.

The missing internal step is a comparison that covers admissible diagrams
whose witnesses can carry a growing number of independent readings.
The argument reducing a witness to two representatives has no such scope.
Which supports, sizes and costs exhaust the intended class must be derived
before using a restricted result to decide the general question. Neither
identification with geodesic entropy nor identification with classical
machine time occurs in this derivation.

## Reproducing the checks

From the package root `concise-ch2-cp2-rh` run

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B complexity/check_complexity.py
python3 -B complexity/test_complexity.py
```

With the [prepared predecessor](../polarization/README.md#verification),
`python3 -B complexity/check_complexity.py --replay` compiles the 74 sources
under the shared one-worker guard, capped at 9,536 MiB. It applies the
existing direct-cycle patch only in a temporary directory. The check uses
the pinned Lean executable and the kernel at trust level zero.

The [premise inventory](../verification/complexity/premises.md) lists the
complete statements, proposition arguments and dependency paths. The
[checker](check_complexity.py) checks the three original binder domains,
pins the reviewed conclusions, and requires all new helpers in the general
tree. Outside the 3,266 declarations of selection it permits only the new
local declarations, three generated matchers and four pre-existing count
lemmas from [RHWhole](../RHWhole.lean). The general tree has no additional
logical primitives, Mathlib, declared axioms or built-in natural numbers.
The separate closed example inherits natural numbers solely through
`polar_closed`. The [replay](../verification/complexity/replay.txt) also
checks rejection of a corrupted proof.
