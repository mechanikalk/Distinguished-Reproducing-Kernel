# Which positions does one signed reading recover?

**[The general internal equality](../bsd-general/BUClaim.lean#L26) remains open.**
The [new result](BZkReturn.lean#L23) identifies the original line closure from
bounded observations and proves what changes when those observations must
succeed at every sufficiently late square. The equation, previous seeds and
coefficient row stay fixed throughout.

## Where choices enter

The [input](../polarization/RHPolarSelection.lean#L46) specifies a relation, a
positive entry and two return equalities. Choosing the family of short cubics,
the line rule and the signed growth test states the question. The proof does
not show that these are uniquely selected questions. Once one equation is
fixed, [the inversion theorem](../bsd-inversion/BIvJoint.lean#L24) fixes the
normalized row and totals under every admissible change of presentation.
[Equality of the totals](../bsd-general/BUReading.lean#L19) even fixes the
depth. The [paper's common span](../../papers/bsd-compact-dual/tex/main.tex#L324)
requires a statement about the same span and its radical. The two readings
using the same cubic do not supply that statement by definition.

Write $F=\mathrm{BUCoeff}(A,B,h)$, $G=D^i F$ with the original divisor sum
$D$, and $j=i+1$. For a retained prime $p$, the second difference of the
double total of $G$ is $G(p)$. The actual number of affine hits plus
$G(p)$ is $p+i$. Keep the signed cell of a proposed pair marked and read
[the remaining count and sum of surviving indices](../bsd-tail/BARead.lean#L20)
together. Call them $a$ and $s$.

* [The immediate test](BZkNow.lean#L23) asks for $a+G(p)+1=p+i$.
  One prime [wide enough](../bsd-cell-return/BCeWide.lean#L22) for a box
  works for every pair in it.
* [The endpoint test](BZkMark.lean#L22) uses the existing
  [square inequality](../bsd-square-return/BSqBase.lean#L27) for this
  deletion. It also requires $s$ to differ from the unmarked index sum.
  A miss leaves the sum unchanged. [The change lemma](BZkChange.lean#L22)
  proves the converse too, even over an earlier list containing misses.
* [The joint test](BZkMark.lean#L44) proves that one such success at a
  positive endpoint forces the actual point and the correct calibration
  at that endpoint for **all** admissible lists and boxes at that prime.
  This uses both outputs of the same grid scan. The index sum is extra
  information available from the equation. The coefficient alone records
  the count.

## Recovering the span

[The bounded rule](BZkRead.lean#L27) keeps row agreement, three points on
one line and the original multiplicity test $x+y+z=m^2$. All three signed
pairs and the slope and intercept fit one common box. The seed set supplies
only positions. Every use of a signed pair must pass the chosen observation.
The rule uses the same universal quantification over closed readings as the
original span. This is a bounded witness theorem, with no assertion that a
fixed bound decides membership in the full span.

[Closure](BZkBox.lean#L50) follows by taking one radius covering the two
earlier recoveries, all three signs and the line. Conversely, any original
closed family containing the observed seeds accepts every bounded derivation.
[Adding a live seed](BZkStep.lean#L31) therefore gives exactly the original
relative span. [One success](BZkNow.lean#L32) persists at every larger box,
every wide retained prime and every divisor depth. A failed recovery in
the full span excludes success in every such test.

[The step](BZkStep.lean#L23) keeps the previous seeds fixed. For every new
$y$ obtained by adjoining $x$, there must be a new $z$ obtainable from $y$
whose adjoining cannot recover $y$. [Passing to the observations](BZkChain.lean#L39) and
[returning to the original chain](BZkChain.lean#L54) identify the entire
resulting span. No verified point, trial, free generator or earlier chain
is supplied to the observation test.

## What the tail adds

[At a single endpoint](BZkFace.lean#L23), successful recovery means exactly
bounded recovery from the true points **and** success of the original grid
test. The grid condition is common to every seed set and target in that box.
[On the tail](BZkTail.lean#L62), for any seeds $C$ and position $z$,

$$
\mathrm{Tail}(C,z) \iff \mathrm{Now}(C,z) \land \mathrm{BOFades}(F,j).
$$

The tail takes arbitrarily large retained primes, then all sufficiently late
squares at each prime. The radius can vary with the square. One positive
recovery supplies an observed seed. The bound on all these squares gives
the original growth condition through [the reverse estimate](../bsd-square-return/BSqReverse.lean#L22).
Conversely, a single witnessing box suffices under fading.

[For a positive chain length](BZkRank.lean#L37), the same seed family passes
the tail test exactly when it passes the immediate test and the row fades at
$j$. At length zero the empty chain alone tests no endpoint. [Existence of
an immediate chain](BZkRank.lean#L57) is equivalent to original independence
at every length $k$. At $k=j$ the two parts of the tail result are the two
sides of [the original question](../bsd-general/BUClaim.lean#L20).

This locates the missing implication precisely. A successful endpoint with
a change of position sum resolves the entire box. Its calibration is the
same for every successful recovery, regardless of the number of independent
choices. The proof supplies neither the eventual calibration from a chain
nor a chain from eventual calibration. The initial growth condition in
[the step criterion](../bsd-general/BUClaim.lean#L32) also remains open.

## A finite check

For $y^2=x^3-x+1$, radius one, $p=5$ and $j=1$, the check succeeds at
$n=36$. Starting at $x=1$, the tangent $y=x$ gives $x=-1$. The horizontal
line $y=1$ then gives $x=0$. Starting at $x=-1$ alone recovers only itself
in this box. Failure in this box says nothing by itself about larger boxes.
At $n=121$, deleting $(0,0)$ passes the inequality but leaves the sum of
indices unchanged. The joint test rejects it.

The [finite checks](readings.py) used 992 square endpoints over the sampled
primes and depths. They found 44 false singleton successes before testing
the index sum and none afterwards. They compared 5,952 bounded recovery
queries. These checks supply no input to Lean.

## Checking the restrictive conjunctions

The [earlier review](../bsd-prefix-descent/CONJUNCTIONS.md) identifies the
first places where both tests occur after expanding definitions. Three
comparisons are especially relevant here.

* [Agreement of the readings](../bsd-inversion/BIvJoint.lean#L24) rules out
  tuning the representative or using another normalization.
* [The supported part](../bsd-span-growth/BSrMatch.lean#L74) detects the
  matching depth. The complementary estimate remains in the joint conclusion.
* [Earlier square trials](../bsd-square-return/BSqJoint.lean#L23) already
  require freedom in [their definition](../bsd-cell-return/BCeTrial.lean#L21).
  The bounded recovery in [bzk_rank](BZkRank.lean#L57) removes that premise
  by testing every forward and reverse recovery directly. Its second
  equivalence still contains the growth conjunct.

The [dependency checks](check_finite_span.py) reject use of the original
point or rank predicates and the growth conclusion inside the two observations.
The bounded line rule has no input from the prime grid until one of those
observations is supplied. Only the proof comparing the rules uses both.
The audit detects dependencies in the checked inventory. It cannot exclude
a new mathematical argument.

## Verification

[The general theorem](BZkReturn.lean#L71) takes the original input and
proves the comparison before invoking the membership rule. The [closed
witness](BZkModel.lean#L21) instantiates it in the existing model.
The [guarded build](../verification/bsd-finite-span/build.txt) checked 27
new theorems and nine definitions in 12 modules with no axioms reported.
[Kernel replay](../verification/bsd-finite-span/replay.txt) verified 2,280
compiled modules, reproduced 11,735 declarations and checked 9,302 theorem
statements. The general proof has 8,483 declarations and 6,861 theorems.
Lean natural numbers and the field model occur only in the closed witness
part of this inventory. The inherited logical primitives and Lean kernel
remain in the verification boundary.

The [joint statement review](../verification/bsd-finite-span/review.txt)
found 13 definitions and ten theorem statements mentioning BUBSD directly.
All put it on one side of an equivalence. The [tests](test_finite_span.py)
also cover the 31 earlier places where the two tests first meet, plus
the new comparison in bzk_rank.

From the project root the checks run in this order.

~~~sh
python3 -B bsd-finite-span/check_finite_span.py --build
python3 -B bsd-finite-span/replay_checked.py
python3 -B bsd-finite-span/test_finite_span.py -v
python3 -B bsd-finite-span/review_finite_span.py
~~~

The replay uses verified compiled objects. The checker's `--replay` option
rebuilds from source. Both use the single-process guard.
