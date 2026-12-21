# Branching in the return law

## Does low branching for verification imply low branching for construction?

**No. Counting the original branch distinctions gives
$P_{\mathrm{branch}} \ne NP_{\mathrm{branch}}$ internally.** Here
$P_{\mathrm{branch}}$ means families admitting polynomially bounded
witness construction and $NP_{\mathrm{branch}}$ means families
admitting polynomially bounded verification. These names describe
the [comparison in the public theorem](BranchReturn.lean#L7193).
The proof exhibits one family in the second class and outside the
first. Even deciding whether a witness exists exceeds every generated
polynomial bound for that family.

Here is the test that makes this statement precise. At depth $n$ the
input is blank or marks one of $2^n$ parents. Its recovered width is
$n+1$. Count how many individual marks change a given answer from
the blank. [The three task formulas](BranchFootTasks.lean) turn
those counts into exact raw branching bounds for any legal request.
The [family theorem](BranchFootIntrinsic.lean) gives the same
polynomial comparison for arbitrary definite questions respecting
agreement, with polynomial bounds on both route depth and the number
of original contacts fixing each question at the blank.

For example, accept exactly the marked parent. With eight possible
parents, checking one proposed parent takes one test. A constructor
can leave one parent untested and return it if all seven tests miss.
Leaving two untested would require the same answer to be correct for
either mark. Deciding existence must also distinguish the blank
from the eighth mark. The three exact counts at depth $n$ are
$1$, $2^n-1$ and $2^n$.

The [family is fixed](BranchFootFamily.lean#L147) before any proposed
polynomial bound. It contains all legal requests that admit the
one-question check with one original contact per question. The marked
parent request belongs at every depth. For each proposed bound the
proof finds a depth where that request defeats it. The route may
vary with the request and the depth. Only the bound must work
across the family.

**What changes if the last square is already available?** The
[same internal comparison](BranchReachReturn.lean) then permits
verification, construction and decision for every legal family on
these records. One entry of the last square can settle existence.
[Fixing its answer at the blank](BranchRelayExact.lean) requires
$2^n$ original contacts. Both statements are proved from the same
datum.

The [paper](../../papers/determining-algorithmic-complexity/tex/main.tex#L361)
guides the verification and construction comparison. Whether every
low-entropy transition in its wider setting has polynomially bounded
contact requirements is a separate question. The branch-count
separation uses no identification with entropy or machine time.

## How the two branches arise

**Every nonblank input on a unit axis allows exactly two different
return tables. Both yield the same composite at every point. At the unit,
those two tables are precisely the incidence tables of the two selected
faces.** A blank input allows only the empty table.

[The general theorem](BranchReturn.lean#L19) starts with the unchanged
[return datum](../polarization/RHPolarSelection.lean#L46) at
`4fe8bb34e`. It applies to every recovered unit. Tables agree when they
agree at each entry. Points agree when they have the same row. These are
the equalities used below.

Feeding each witness back as the next input gives **exactly $2^n$
distinguishable tables at depth $n$** over every live axis input. At that
depth all their unit-row actions have the same diagonal reading. The
[public statement](BranchReturn.lean#L81) also tests the products of
independently chosen witnesses.

[Symmetry and continuation](BranchReturn.lean#L127) give a further
test. If the input table has a diagonal contact, exactly **one** of the
witnesses at each depth can continue in a symmetric family. If the
input is symmetric with no diagonal contact, its two first witnesses
are exchanged by reflection. No test invariant under that exchange
selects just one of them.

[One initial orientation](BranchReturn.lean#L199) suffices for
arbitrarily many steps. The construction uses the input diagonal and
two positive roots per step. After the first step the same operation
works for every output without an orientation argument.

[One further return](BranchExtraction.lean#L19) suffices to recover
the positive solution by composition with the transpose. Every
positive table reading preserving products and agreement gives the
same value on all the verified witnesses at the same depth over an
input. Both face inputs have unit value under all those readings.

[Each branch splits again](BranchReturn.lean#L336). At any finite
depth, two terminal tables reveal whether their first branches agree.
The two possible comparisons are the selected faces themselves. A
single entry of the comparison gives a relative **1 for agreement**
and **0 for exchange**.

[Ask for a particular entry](BranchCell.lean#L21) among the terminal
tables. Reading that entry at the leaves and adding up the tree always
gives 0 or 1. The same answer follows directly from the entry's pairing
and a power test. The first method uses the two subtrees. The second
proof does not enumerate either one.

[The two-coordinate crossing](BranchReturn.lean#L454) is
reversible on tables. Reading a table through its opposite identifies
exactly the two roots of its square. An entry of the original return
can therefore be evaluated at the preceding table before choosing a
root. An entry of the witness itself can distinguish the two roots.
[An operation survives the round trip](BranchPairedSection.lean)
exactly when it respects agreement and the exchange of opposites.

For the simultaneous prohibitions, [one fixed choice of child](BranchLocalReturn.lean)
allows every intermediate record to cross and come back intact.
[Rebuilding supplied tables entry by entry](BranchFreshReturn.lean)
still leaves different branch requirements for a supplied check, a
decision and a witness. This comparison leaves the cost of the
readings themselves open.

A [clean round trip](BranchWireReturn.lean) can retain exactly the
distinctions encoded by a fixed sequence of binary readings. The
[least signal sizes](BranchWireCost.lean) depend on whether the return
needs to give one answer, produce a child or support every later check.

For [independently varying candidate and input depths](BranchFiberReturn.lean),
a common verifier record gives a witness within the same two path
allowances. Individual checks made with the candidate already supplied
can require far fewer answers.

The [number of final alternatives](BranchSlotReturn.lean) determines
how many binary answers are needed when the total may vary. For
one-step checks a direct construction returns a witness without
keeping a history of the questions.

The [same pair](BranchSpanLoss.lean) needs an extra binary answer
to recover a prescribed original value. It needs none if the unit
also works. The [least number of alternatives](BranchSpanReturn.lean)
is attained for every eligible task, without counting histories.
For [every reading of least positive depth](BranchPrefixReturn.lean),
pairing alone loses a distinction required for a common answer.

[After any finite visible reading](BranchResidualReturn.lean), the
least additional depth is the same for two ways to reach a common
answer. Each change may protect just this task or all subsequent
uses of the next reading. The endpoint can vary.

[A fixed shortcut](BranchExecuteDirect.lean) can return the answer
from the final readings alone exactly when each group of inputs with
those readings admits a common answer. The [least remaining depth](BranchExecuteReturn.lean)
is attained by one supplementary path for all the first values.

[Across whole families](BranchRateReturn.lean), supplied checking and
construction agree under the stated schedule comparison exactly when
one generated schedule covers the full parent pattern at all depths.
The [two examples](BranchRateReturn.lean) give opposite outcomes
with the datum unchanged.

[Choosing a parent after the return](BranchScaleLater.lean) requires
enough information to recover every mark. The [same capacity test](BranchScaleReturn.lean)
applied to one parent and to the full input gives different rates
under a split and opposite family comparisons. [Deciding existence](BranchScaleDecision.lean)
needs the full total allowance in the worst case, yet a single final
question suffices in the stated model.

[Expanding the joins](BranchHeightReturn.lean) to questions about
individual parents gives an exact height for the task. [Two local
equations](BranchHeightLaw.lean) determine it independently of the
route. In this comparison the family thresholds for existence and
witness production coincide.

[One original unit-axis query](BranchSparseCrossing.lean) describes
exactly the markings obtainable by contact with one supplied
table. [The same crossing](BranchSparseReturn.lean) can recover
every mark and a witness on those inputs. Allowing one fixed
fallback changes the exact criterion for a witness alone.

[One group of inputs giving the same live output](BranchRepeatIntrinsic.lean)
determines how many two-sided returns occurred among fixed products.
[A question survives](BranchRepeatForget.lean) exactly when it agrees
within each such group. [A contact anywhere in the unit row](BranchRepeatReturn.lean)
and a contact in one fixed cell give different requirements.

[One product with the transpose](BranchTraceSharp.lean) detects a
mark at every depth on contact inputs. A [middle row](BranchTraceLoss.lean)
can still identify the parent after the final table has lost that
information. [The least product height](BranchTraceDecision.lean)
changes when several parents may be marked together.

[A proposed middle name](BranchInquiryLiteral.lean) gives one
parent test or always fails. [Returning the matching row](BranchInquiryPrices.lean)
requires seven such questions for eight parents. [The family
comparison](BranchInquiryReturn.lean) even allows a fresh product at
each question. It gives the same threshold as the earlier comparison
on independent marks. [Reading a product entry](BranchInquiryChoice.lean)
changes what is possible. With eight parents and one possible mark,
four such answers cover every request in the comparison, including
the empty case. [Three pairwise contacts](BranchInquiryTriangle.lean)
give a separate local constraint on a binary split.

[Start with the original table](BranchSourceReturn.lean). A single
chain using only the unit probe supplies every stage. With eight
parents, three returns put the presence test in one fixed entry.
Four binary answers taken from the stages in reverse order recover
all marks. [No path of binary observations](BranchSourceWidth.lean)
respecting mark agreement can do this in fewer questions.

[Copying each mark to both children](BranchPoolReturn.lean)
preserves every answer. Each entry of either presentation reads
at most one entry of the other. [No single product expression](BranchPoolObstruction.lean)
performs the whole reassignment. For eight parents and at most
one marked parent the presence question takes one observation on
the parent union and eight on the child union.

[Expose the middle row](BranchMatchGraph.lean) by reading through
row agreement itself. On the same copied input, one observed cell
now settles presence. [Which half contains the mark?](BranchMatchLaw.lean)
For eight parents the specified half still takes four observations
to decide and three to return a witness whenever possible.

[Keep both selected faces](BranchTwinReference.lean) as the matching
reference. The same half then has a [single-cell test](BranchTwinHalf.lean)
after two self-compositions. [Three positive columns](BranchTwinWitness.lean)
certify a match. Their cost of discovery remains open.

[Allowing only some squares](BranchReachSharp.lean) gives exact
minima for detecting a mark, returning a candidate and recovering
the whole record. [The family comparison](BranchReachReturn.lean)
changes between half the height and the full height.

[One square](BranchRelayPrepare.lean) at an active cell has two
possible middle rows. After $n$ squares the [blank answer](BranchRelayExact.lean)
requires $2^n$ original contacts to fix. On a live input,
[one positive contact](BranchRelayStable.lean) can fix all the stages.

[Counting the marks that change an answer](BranchFootTasks.lean)
gives exact raw costs for verification, construction and decision on
these records. The same counts [characterize the families](BranchFootIntrinsic.lean)
when a shared polynomial bounds both depth and the contacts needed
to fix each question at the blank.

[Counting distinguishable answers](BranchReturn.lean#L441)
makes the difference precise. For a test with a definite answer on
each terminal, compare its answers after every common return to the
unit. At depth $n$ the resulting distinctions are exactly those of
the tables at some earlier or equal depth $j$. The number of distinct
patterns of answers is $2^j$.

[Choosing a witness](BranchReturn.lean#L569) raises a different
question. If only the first $j$ splits of a context are known, a
single choice can serve every continuation exactly when **some**
depth-$j$ subtree passes throughout. To preserve every answer about a
submitted candidate, **each** depth-$j$ subtree must give a uniform
answer. For the entry constructed from the original two-sided return,
two contexts can share a witness precisely when their paired readings
agree. [Any requested entry](BranchQueryChoice.lean)
of that return determines a parent to test. A single lift supplies a
witness whenever one exists.

[Simultaneous prohibitions](BranchReturn.lean#L696) can express
**every definite, agreement-stable question that survives the paired
reading**. Fix a candidate one split below a family of $2^n$ parents. Vary which
unit-row entries are forbidden. The least information needed to check
the candidate concerns its one parent. A uniform witness rule must
retain at least $2^n-1$ parents. Existence requires all $2^n$.
These counts measure dependence on the supplied prohibitions.
[Interleaving products and guiding questions](BranchInterleavedReturn.lean)
gives a separate comparison of the paths that use those answers.

[Can a whole row combine all the answers?](BranchReturn.lean#L850)
A comparison of complete rows detects the absence of a passing
terminal. If one passes, the proposed intermediate relation fails
both alternatives of the original return law. A second construction
uses [the only two supplied tables](BranchRepeatable.lean) unchanged
by self-composition, up to entrywise agreement. They are the unit and
the blank table. [Combining them at each split](BranchCombineReturn.lean)
reproduces the result of the global comparison.

[What if every factor has an inverse?](BranchReturn.lean#L1186)
With $d=2^n$ parents, a product of local reversible tables needs at
least **$d+1$ distinct outputs** to detect whether any parent passes.
That bound is attained. If the same output must also give a passing
terminal whenever possible, the exact number is **$2^d$**. [A witness alone](BranchReturn.lean#L1226)
needs only **$2^{d-1}$** outputs. Pairing can erase one answer
while preserving the ability to select a witness. These are counts
of whole tables across inputs. A single entry can still give the
decision for the first construction.

[Let one reading choose the next subtree](BranchReturn.lean#L1439).
For the same parents, **$n$ binary answers** suffice to choose a
witness whenever one exists. **$n+1$** suffice to distinguish failure
as well. Both bounds are sharp even if the binary questions are
unrestricted. On the all-rejecting input the products supplying the
first $n$ answers together use $2^n-1$ different parents. The last
answer checks the remaining parent.

[What can one crossing actually read?](BranchReturn.lean#L1600)
Let each entry of the input table depend on one parent answer.
The parent may vary with the entry and with the input. If the table
always has the original views or is blank, **one fixed parent
determines the whole table**. Every definite reading of such a
table can be realized on a live input by pairing and crossing back.
With both conditions at each step, [exact depth](BranchReturn.lean#L1643)
is **$2^n-1$** for a witness and **$2^n$** even for failure alone.
The product used above shows why the entry condition needs checking.

[Can sharing the product save combinations?](BranchReturn.lean#L1881)
A live product that detects failure needs **$d-1$ binary
combinations** even with unrestricted reuse of earlier results.
The same product takes **$n$ layers** when the two children can
be formed together. Both counts are sharp. For a witness alone,
pairing can remove one more combination when $d$ exceeds one.
That saves a whole layer only at the first split.

Depth counts successive layers. The [branch comparison](BranchFootReturn.lean#L157)
counts the original distinctions those layers resolve. The counts
can differ even when the outcome is a single bit.

## Why the same table occurs twice

The last return equation asks for a single table $T$ that works for all
comparison tables $S$ with the same views. At a unit $e$, an axis input
$x$ and an axis test $t$, it requires

$$
S(x,t) \longleftrightarrow (T \star (S \star T))(e,t).
$$

Here $\star$ is the datum's [whole-row return](../profiles/RHViews.lean#L31).
What happens to a different row $i$, or a test outside the axis? Can two
choices of $T$ give different answers there?

1. [The two view conditions](BranchScale.lean#L18) constrain entire rows
   and columns simultaneously. Matching the unit row of $T$ to a row
   $a$ of $Q$ forces the matching row for every $i$ to be $ai$.
2. [A single positive entry](BranchScale.lean#L33) $T(i,t)$ measures
   $b=\langle i,t\rangle$, where the brackets denote the recovered
   pairing. The proof derives $ab=e$, and $T(u,v)$ holds exactly when
   $\langle u,v\rangle=b$. Two tables with the same views as $Q$
   that share one positive entry agree everywhere.
3. [The double use of the table](BranchSquare.lean#L20) gives
   $(T\star(S\star T))(i,t)=S(a^2i,t)$ in the sense of equivalent
   entries. Testing only the original local equation at $S=Q$ forces
   $a^2=x$. Conversely that equation suffices for every $S$.
4. [The two alternatives](BranchAlternatives.lean#L57) have actions
   $a$ and $-a$. Both occur, their tables differ, and every other
   proposed table passing the original test agrees with one of them.
   For each $i$ there is a single row $j=xi$ that works for **all**
   return tables, intervening tables and tests. The empty case is proved
   separately before any cancellation.
5. [At the unit](BranchUnit.lean#L31) the local return test itself
   recognizes exactly the two faces through their contact relations.
   They differ on $(e,e)$ and both return $S$ unchanged for every
   same-view $S$. No face is assigned a complexity class.

## Which branches survive repetition?

Take any table $R$ with the original views. Its unit row gives a live
axis input $x$. The [comparison at that row](BranchMixed.lean#L19)
proves that the original local test for $T$ is equivalent to the two
conditions that $T$ has the original views and $T\star T$ agrees with
$R$ at every entry. This allows the same question to be asked again of
each witness $T$.

| Reading | What it distinguishes |
| --- | --- |
| A terminal table after $n$ successive choices | Exactly $2^n$ tables up to agreement of all entries |
| A positive entry on its unit row | This table alone among tables with the original views |
| The diagonal pairing of the unit-row action | One value across all alternatives at a fixed depth and input |
| A completed return at the preceding step | One action for the two choices immediately above that step |
| A product of two independently chosen witnesses at that step | Whether they agree, as measured by the two faces |

### Counting tables

The [growth theorem](BranchGrowth.lean#L19) uses the recovered counts
`rc_count`, order `ro_less` and powers `rpow_at`. Its local expression
`stage d x T` says that $T$ has the same views as $Q$ and that the
action $a$ of its unit row satisfies $a^d=x$. Why use this power?

* At $d=1$ it just matches the starting row.
* At $d=1+1$ it is equivalent to the entire local test for live $x$.
* For every recovered count $d$, the [two directions of the transition](BranchFeedback.lean#L48)
  identify the test at $d+d$ with having the original views and passing
  the test at $d$ after replacing $T$ by $T\star T$.

This gives the exponent for repeated return. A separate
[counting proof](BranchCount.lean) shows that the exponent also counts
the tables. At each step the two opposite solutions have disjoint
sets of descendants because a power has only one value up to its row.
The [interval proof](BranchInterval.lean) splits the indices below $d+d$
at $d$. The [join](BranchJoin.lean) places the two previous indexings
into the two halves. The order of the halves makes no claim about a
preferred sign.

For $d=2^n$ the [table proof](BranchTables.lean) supplies a relation
$I(i,T)$ covering every recovered index $0\le i<d$ and exactly the
tables passing the repeated test. For every two related pairs it proves

$$
i\sim j \quad\Longleftrightarrow\quad
  \forall s,t,\quad T(s,t)\leftrightarrow U(s,t).
$$

Thus using another name for the same index cannot give a new table,
and different index rows give different tables. Zero is a count.
Every depth has a successor, every live axis input has a witness at that depth, and the
next count is strictly larger and exactly double. The earlier
[repeat calculation](../RHRepeatBranches.lean) suggested the comparison.
It uses host natural numbers for stages and supplies no proof term here.

### Obtaining one witness

The [single-witness proof](BranchMixed.lean#L83) starts at a table
matching the input row. It establishes an exact extension rule. A table
$R$ passes at $d$ if and only if some table $T$ passes at $d+d$ and
$T\star T$ agrees with $R$. In the forward direction the proof applies
the original return to the unit row of $R$. In the reverse direction
it verifies the supplied $T$ by self-composition. This works for
**every** passing $R$.

Iterating the forward direction proves existence at each depth without
using the counting theorem. The checker tests this separation on the
transitive proof dependencies. The original return is existential.
This proof gives no time bound or implementation for obtaining its
witness and makes no simultaneous choice across all inputs.

### The invariant and the two faces

Write $D(a)=[a,a]$. The [diagonal proof](BranchDiagonal.lean) first
derives $D(a^2)=D(a)^2$. Two diagonal values with equal squares agree
because the opposite case forces both to be zero. Repeating the test
gives, whenever $a^{2^n}=x$ and $b^{2^n}=y$,

$$
D(a)\sim D(b) \quad\Longleftrightarrow\quad D(x)\sim D(y).
$$

In particular, $Q(a,a)$ holds exactly when $Q(x,x)$ does. All branches
above the unit remain on its diagonal. For a general input the proof
compares equalities of diagonal values across pairs of inputs. A
positive entry on the unit row can still distinguish the tables.

Now let $S$ and $T$ be any two witnesses whose squares give $R$.
Write $K_0$ for the contact table of $K$. The
[mixed comparison](BranchMixed.lean#L44) gives both equivalences

$$
S\star T\simeq R \iff S\simeq T,
\qquad
S\star T\simeq R\star K_0 \iff S\not\simeq T .
$$

At $R=K_0$ the two outputs are exactly $K_0$ and $Q$, the contact
table of $L$. Both possibilities occur. Also $Q\star Q$ and
$K_0\star K_0$ both give $Q$. A choice of a root for each table that
respected every product would therefore have to choose both $Q$ and
$K_0$ for $Q$. They disagree at $(e,e)$. The
[obstruction](BranchComposition.lean#L19) rules out that precise
compatibility requirement. No such requirement is imposed on a
witness constructor.

## When does symmetry select a witness?

Write $R^\top(i,j)=R(j,i)$. In this section each table has the
original views. A table is **symmetric** when $R\simeq R^\top$.
A **diagonal contact** means that $R(z,z)$ holds at some point $z$.

These tests come from two parts of the datum. Its view condition asks
about both rows and columns. Its unit test asks for a contact on the
diagonal. We can apply both tests to the very table used in return.
The [mirror](BranchMirror.lean#L38) acts on the original points, fixes
the origin, unit and transverse frame point, and preserves $Q$.
Reflecting both inputs reverses the ordered cell on each face at the
same output. In every same-view table, for $x$ reflected to $u$ and
$y$ reflected to $v$, it gives $R(x,y)\iff R(v,u)$. This holds up to
rows, without any assumption of unique names.

Suppose $R$ acts by $x$ at the unit. The
[transpose and contact tests](BranchTranspose.lean) give

$$
R\simeq R^\top\iff x^*\sim x,\qquad
(\exists z,\ R(z,z))\iff (\exists b,\ b^*\sim b\ \land\ b^2\sim x).
$$

In particular these two diagonal observations have different answers.

* The scalar pairing $[a,a]$ of the action of a terminal witness has
  the same value for all alternatives at a given input and depth.
* The table test $\exists z,\ T(z,z)$ can distinguish two symmetric
  witnesses. Its proof constructs an actual contact using an inverse,
  with nonvanishing established first.

For **every positive depth** the [reflection theorem](BranchReflection.lean#L49)
gives the following counts, using agreement of tables.

| Input table $R$ | All witnesses | Symmetric witnesses | Witnesses with a diagonal contact |
| --- | ---: | ---: | ---: |
| Has a diagonal contact | $2^n$ | 2 | 1 |
| Has no diagonal contact | $2^n$ | 0 | 0 |

The last zero follows because a diagonal contact forces symmetry.
At depth zero the test matches the original row. Transposing a
witness takes it to the stage over the adjoint input. It stays over
the same input exactly when $R$ is symmetric.

### Continuing in a symmetric family

The [paper's support question](../../papers/determining-algorithmic-complexity/tex/main.tex#L135)
suggests asking which objects must remain available to repeat a
transition. Here the specific question is what happens if each table
must pass the exchange test at every step. We compare **all** families
$C$ satisfying two requirements. Each member is a symmetric table with
the original views. Each member $R$ has some member $T$ with
$T\star T\simeq R$. These requirements do not prescribe a sign,
a diagonal contact or uniqueness. Symmetry is the condition being
tested. The datum also realizes the case in which it fails.

1. [Largest family](BranchSupport.lean#L74). A table lies in at
   least one such family exactly when it has the original views and a
   diagonal contact. All those tables together form such a family,
   containing $Q$. For any root $T$ of $R$, symmetry of $T$ is
   equivalent to a diagonal contact in $R$.
2. [Least family containing a given input](BranchFamily.lean#L79).
   Starting at a table in the largest family, take all terminal
   witnesses with a diagonal contact over all depths. This collection
   can continue. Every other such family containing the input must
   contain a representative of each of these tables. There is exactly
   one per depth up to agreement. Different depths can revisit a table.
3. [Composition](BranchPositiveProduct.lean#L52). The product of
   two tables with diagonal contacts has one too. The selected roots
   multiply to the uniquely selected root of their product. The earlier
   obstruction to preserving products on **all** tables remains valid.

### When both faces agree that a choice exists

The [selection test](BranchSeparation.lean#L35) quantifies over every
predicate of a table invariant under transposition up to entrywise
agreement. For a **symmetric** input, such a predicate can single out
exactly one verified witness if and only if the input has a diagonal
contact. The [repeated test](BranchReflection.lean#L49) proves this at
every positive depth, even allowing a different predicate at each depth.
In one direction the successful predicate is the witness's
own diagonal contact. In the other direction the transpose of a
passing witness passes again. Uniqueness would force it to be symmetric.

The [two actual faces](BranchTurn.lean#L45) give opposite outcomes.
The contact table of $L$ agrees with $Q$ and admits such a test. The
contact table of $K$ is symmetric and has no diagonal contact. Its
two witnesses are transposes of one another. For each witness $T$
there is a position $i$ with $T(e,i)$ and $\neg T(i,e)$.

The graph matching rows of $T$ against $Q$ passes the recovered
`TableSelected` conditions on $K$ exactly when it passes them on
$L$, and both are equivalent to $T\star T\simeq K_0$. Here $K_0$
denotes the contact table of $K$. Thus testing the graph on both
faces leaves the two alternatives in place. An oriented entry can
distinguish them. Nothing in this theorem requires every possible
construction to use only transpose-invariant observations.

## How much orientation does repeated return need?

The [construction](BranchReturn.lean#L199) uses **at most one quarter
turn for the entire path**, even though the number of verified tables
doubles at each step. Both possible quarter turns are already available
from the compact contact table. The result holds for either choice at
every allowed unit. No preferred orientation is declared.

### Recover the missing row

Take the action $x$ of an input table $R$ at the unit. Thus $R(e,-)$
agrees with $Q(x,-)$. Let $I$ be any table squaring to the contact
table of $K$. Its unit action $i$ satisfies $i^2=-e$. Work up to
agreement of rows throughout. The [diagonal of every verified action](BranchInterface.lean#L51)
$a$ is the same. Its value $r$ can be obtained before $a$ is
known, since $r^2=[x,x]$ and $r$ is positive. Here positive means a
nonzero square of a row fixed by the adjoint.

[Form the sum](BranchBalance.lean#L46) $y=x+r$ and take $p=y+y^*$.
The identities
$$
x y^* = r y,\qquad y^2=xp,\qquad [y,y]=rp
$$
follow by distributing the products and using $xx^*=r^2$. They
pin the scale on both sides of the comparison. The [formula](BranchNormalize.lean#L44)
uses the same $r$ and $y$ in the following two cases.

| Input test | Recover the action $a$ | Why the square is $x$ |
| --- | --- | --- |
| $y$ is nonblank | Take the positive root $d$ of $p$ and solve $ad=y$ | $[y,y]=rp$ forces $p$ positive. Now $a^2p=y^2=xp$ permits cancellation. |
| $y$ is blank | Take the positive root $s$ of $r$ and set $a=is$ | $i^2=-e$ gives $a^2=-r=x$. |

Both cases ask for two positive roots, counting $r$. The
[interface proof](BranchInterface.lean#L19) identifies this request in
both directions with the symmetric continuation already studied. A
positive row is exactly a unit action of a same-view table having a
diagonal contact. A positive root is exactly the action of the unique
continuing witness for that table.

The [operation on complete tables](BranchBuild.lean#L19) writes the
entry at $(u,v)$ by reading $Q(au,v)$. It uses the above equations
for $a$ and verifies the result with all intermediate representatives
allowed to vary. It uses one initial table $I$ for all inputs. At
the contact table of $K$ that table is itself a witness and the
construction returns it unchanged. Existence of $I$ follows from
local return. The formula leaves open the expense of obtaining it.

### What remains after the first step?

Call an input regular if symmetry implies a diagonal contact. This
includes every nonsymmetric input. The [exact test](BranchNormalize.lean#L20)
for regularity is that $x+r$ is nonblank. On those inputs the two
orientations give the very same output. On the remaining inputs they
give different outputs. Either output is always regular. Indeed if its
action $a$ is fixed, $x=a^2$ is positive, hence $x+r$ is positive and
so is $a=(x+r)/d$.

There is a direct way to [retain precisely the common entries](BranchConsensus.lean#L19).
Put the origin in the orientation slot. On regular inputs every
entry agrees with both computations. On exceptional inputs the result
is blank, since a single shared positive entry would force equality
of the two tables. This operation is called `next` in the proof.
It can continue on every regular input. Squaring reproduces the
parent, so distinct regular inputs stay distinct.

For every recovered count $n$, the [iteration proof](BranchRoute.lean#L19)
constructs a single operation $F$ from $n$ applications of `next`.
The same $F$ works on the outputs of **all** first steps. The proof
keeps an induction certificate for that iteration and separately checks
the terminal power $2^{n+1}$. At every positive depth the outputs
agree exactly when the first orientations agree or the original input
is regular. The contact table of $L$ has a single outcome under
this construction and the contact table of $K$ has two. Both still
have $2^{n+1}$ witnesses at that depth.

The theorem establishes one route. It does not establish a least-cost
route or force all constructions to use this normalization. The
positive-root requests, the test for a blank row, and access to a
quarter turn have no assigned prices. A relation with a unique output
up to rows need not yet have a low-cost realization.

## How much of the tree does one question see?

A branch is itself a table eligible for the same return. Call $U$ a
terminal of $R$ at depth $n$ when its recovered action raised to
$d=2^n$ gives the action of $R$. Depth zero has $d=1$. The
[leaf calculation](BranchLeaf.lean#L40) makes this exactly agreement
of $U$ and $R$. There is no last indivisible table. A leaf is the end
of the decomposition being examined.

### Read the first split from the terminals

The [first return](BranchLeaf.lean#L65) gives the recursion

$$
U\in L_{2d}(R)
\quad\Longleftrightarrow\quad
\exists S,\quad S\star S=R,\quad U\in L_d(S),
$$

where $L_d$ denotes the relation called `level` in the proof. All
equalities of tables mean entrywise agreement. [Two actual roots](BranchSubtree.lean#L38)
$S,T$ work at every remaining depth. Their descendant sets are
inhabited and disjoint. A terminal at a specified depth fixes its
ancestor, so even replacing a terminal by an equivalent table cannot
move it between subtrees.

Take two terminals $U,V$ of $R$ with first branches $S,T$, now allowing
$S=T$. Seek a table $B$ with the same views such that

$$
U\star V\in L_d(R\star B).
$$

[Composition and cancellation](BranchCompare.lean#L44) reduce this
condition to $S\star B=T$. This determines $B$ up to agreement.
[The unit entry](BranchSwitch.lean#L37) reads the result.

| First branches | Comparison table | Entry at $(e,e)$ | Intrinsic row |
| --- | --- | --- | --- |
| Agree | Contact table of $L$, equal to $Q$ | Present | $e$ |
| Differ | Contact table of $K$ | Absent | $o$ |

The two rows are [precisely the counts below the doubled unit](BranchLeaf.lean#L20).
[Comparing through a third terminal](BranchRelative.lean#L68) composes
the comparison tables by $\star$. The bit reports a relationship.
Interchanging the names of the children changes nothing.

### Read a fixed entry from the tree or directly

Fix $i,j$. Does any terminal contain that entry? For a general test of
terminals, existence distributes over the two subtrees as a disjunction.
For an entry we can say more. A hit identifies the entire same-view
table. Hits on both sides would identify terminals from disjoint
subtrees. Thus the answers to the two child questions cannot both be 1.

At a leaf read the entry itself. Use the unit row for a hit and the
origin row for a miss. [At each split](BranchAdditive.lean#L64) the
parent answer is exactly the intrinsic sum of the two child answers.
The [recursive relation](BranchFold.lean#L20) starts with those leaf
entries and closes only under this addition at distinct roots. It
mentions neither terminal membership nor a proposed answer at the
parent. [Both directions](BranchFold.lean#L54) give existence and
uniqueness up to rows, including the all-zero case.

There is an independent [direct calculation](BranchCell.lean#L21).
Let $p$ be the recovered pairing of $i,j$. If it is zero, no table
with the same views can contain the entry. Otherwise put $a=p^{-1}$.
The action with scale $a$ realizes the entry and every table containing
it agrees with that one. Writing $x$ for the parent's action at the
unit, the whole tree gives 1 exactly when

$$
a^d=x.
$$

The inverse is used only on the live branch. [Equality of rows](BranchCell.lean#L57)
is tested by the origin of their difference. No decision procedure
for arbitrary predicates on tables is used.

[Both patterns occur](BranchExamplesTree.lean#L21) at every split
and every finite depth. Take a contact in the unit row of a terminal
on each side. The two questions may depend on the depth.

| Entry asked for | Parent | First child | Second child |
| --- | --- | --- | --- |
| $(e,j)$ | 1 | 1 | 0 |
| $(e,k)$ | 1 | 0 | 1 |

The parent answers alone cannot say which child supplied the hit.
The table count doubles at every split while the answer to a single
entry question remains binary. The proof supplies both readings of the
same tree. Neither the count of leaves nor the value at the parent
measures the work needed to obtain the answer.

### Which witness does a hit give?

[Witness reconstruction](BranchWitness.lean#L21) uses the same $p$
as the direct test. For any specified coordinates $i,j$ with pairing
$p$, the leaf sum is 1 **if and only if** the table

$$
T_p(u,v)\quad\Longleftrightarrow\quad
\text{the pairing of }u,v\text{ has row }p
$$

is a terminal at the requested depth. The expression defines the table
even for the blank pairing. In that case neither side holds.

Every terminal has an entry in its unit row. Consequently every
terminal can be written as some $T_p$ up to agreement, taking $p$ from
a question $(e,j)$ with answer 1. For a test $P$ unchanged by replacing
a table with an agreeing one, the exact search question is now

$$
\exists j,p,\qquad p=\langle e,j\rangle,\qquad
\text{the answer at }(e,j)\text{ is }1,\qquad P(T_p).
$$

The table is recovered from a successful question. Which question
to ask can still depend on $P$. The theorem gives neither a preferred
column nor a rule for deciding every $P$.

## When can a return skip a split?

Consider the datum's original question $U\star(S\star U)$, with $S$
a comparison table and $U$ one of the roots of $A$. Can this be read
before deciding which root to use? What survives a change of face?

### Match the two coordinates

Write the recovered coordinates of $x$ as $([x,e],[x,f])$.
[Changing the signs of both](BranchTwoCoordinates.lean#L22) picks
a unique opposite row $n$. The three conditions below are equivalent.

1. Both coordinate sums vanish.
2. The recovered sum of $x$ and $n$ is the origin.
3. The whole contact row of $K$ at $x$ agrees with that of $L$ at $n$.

There is also a [test using kernel values](BranchTwoCoordinates.lean#L58).
At any column $y$ take $c$ from $K(x,y)$ and $b$ from $L(n,y)$.
They are reciprocal in the recovered relation, which includes the
case where both values vanish. The two actions satisfy

$$
\big(\forall p,z,\quad cp=z\ \Longleftrightarrow\ bz=p\big)
\quad\Longleftrightarrow\quad \neg\mathrm{Links}(K,x,y).
$$

At a contact both values are zero and the action cannot recover the
unit. The coordinate match itself still works there. These are
statements about the two coordinates and the two faces selected in
the proof. Interpreting the coordinates as external $\mathbb C^2$ or
the faces as external geometric spaces would require identifications.

### A reversible crossing and a reading with two preimages

Let $C(U)$ test the first argument of $U$ at the opposite coordinates.
The [crossing proof](BranchCrossing.lean#L38) identifies it with
$U\star\mathrm{Links}(K)$. On the same-view tables $C(C(U))=U$.
It exchanges the two roots of $U^2=U\star U$. The crossing alone
preserves every table distinction.

Use the same whole-row operation to [read the two together](BranchPairedReading.lean#L22),

$$
B(U)=U\star C(U)=C(U^2),\qquad C(B(U))=U^2.
$$

Two such readings agree exactly when their inputs agree or one input
is the opposite of the other. The reading therefore drops precisely
the final split. For any test $F$ respecting table agreement,
[three equivalent conditions](BranchFactorTest.lean#L22) say when
that drop preserves the answer over a specified parent and depth.

* Some test of $B(U)$ recovers $F(U)$ on every terminal.
* $F(U)$ and $F(C(U))$ agree for every terminal.
* At every preceding table, testing whether some root passes gives
  the right answer for **every** root.

The proof constructs the first test. Cross the mixed reading back,
then ask whether any root passes. This last existential may still
require looking at roots. The next identity bypasses that step for
the original return.

### Two questions at the same split

For every comparison table $S$ and either root $U$ of $A$,
[the actual return law](BranchDirectReturn.lean#L22) gives

$$
U\star(S\star U)=C(S)\star C(A)=S\star A.
$$

All entries agree. The expression on the compact side uses only $S$
and the preceding table $A$. The [search equivalence](BranchDirectReturn.lean#L66)
takes a successful earlier table to any of its roots and sends each
successful root to its square. It also shows that the direct product
on the original side gives the same result. The compact route is
sufficient here. The identity does not force every computation to use it.

Every terminal $U$ supplies [a unit-row entry](BranchObstruction.lean#L43)
present in $U$ and missing from $C(U)$. No test of $B(U)$ alone can
reproduce that entry throughout the family. Its direct pairing test
from the previous section is still available.

## Which earlier branches remain distinguishable?

A single yes or no does not say what happens when the same transition
acts on two different terminals. The datum provides a way to make
that comparison. Fix a parent $R$, depth $n$, and $d=2^n$. Every
[transition between its terminals](BranchDisplacement.lean) is a
terminal over the unit table at depth $n$, and conversely such a
transition preserves the parent. Compare $U,V$ by asking whether

$$
F(A\star U)\ \Longleftrightarrow\ F(A\star V)
\quad\text{for every }A\in L_d(Q).
$$

This compares the full pattern of answers under common returns.
Here $L_d$ denotes the terminal relation, distinct from the face $L$.
The identity is one of the contexts.

* [A hidden difference](BranchContext.lean) gives a nonidentity
  transition preserving $F$ throughout the family. Preservation is
  closed under squaring. [Repeated squaring](BranchInvolution.lean)
  forces the compact exchange into every such closed family.
* Consequently, if even one pair of exchanged terminals gives
  different answers, every distinct pair is distinguishable under
  some common return. [A distinguishing context](BranchDistinguish.lean)
  exists constructively for a test with definite answers.
* Otherwise [the test descends](BranchDescent.lean) to the preceding
  depth. Every earlier context lifts, and composition commutes with
  squaring. This proves the comparison in both directions.

[Induction](BranchCutoff.lean) gives counts $j,k$ with $j+k=n$ and
an earlier test $G$ on the tables at depth $j$. The original test
has the answer $G(A)$ on **every** continuation of $A$ through the
remaining $k$ splits. Two terminals agree under all comparisons
exactly when their ancestors at depth $j$ agree. The
[counting proof](BranchClassCount.lean) indexes those distinctions by
the rows below $2^j$. It also proves that finding an accepted terminal
is equivalent to finding an accepted earlier table. Every such table
has a continuation.

For every terminal and every $S$ there is [a positive entry of the
original return](BranchExactReturn.lean) that retains precisely the
preceding depth. A hit fixes $S\star A$, cancellation fixes $A$,
and common returns distinguish all preceding tables. Thus at depth
$n+1$ the witness-entry example distinguishes $2^{n+1}$ patterns,
while this return-entry example distinguishes $2^n$.

The distinction count measures the information preserved under these
comparisons. It gives no lower bound on how many branches must be
visited. Finding the depth can itself use the two subtrees, and a
direct formula may compute an answer without making all comparisons.

## Which contexts can share a witness?

Fix the parent $R$, the depth $n$ and a question $F$ about a terminal
table. A context $A$ is a return to the unit at that same depth. For
a candidate $U$ the question is $F(A\star U)$. The comparison varies
$A$ and keeps the family of available candidates fixed. The paper's
distinction between checking a submitted candidate and finding one
motivates asking how far each of these questions can descend the tree.

First, [existence is invariant](BranchContextChoice.lean). For every
context $A$ and every $F$ respecting table agreement,

$$
\big(\exists U\in L_d(R),\,F(A\star U)\big)
\quad\Longleftrightarrow\quad
\big(\exists Z\in L_d(R),\,F(Z)\big).
$$

Here $d=2^n$. A context permutes the terminals. Given a passing $Z$,
[solve](BranchSolve.lean) $A\star U=Z$ by reading the unique
transition. The rule respects changes of name for $A$. This tells us
nothing yet about obtaining the first passing $Z$ as $R,n,F$ vary.

### Leave the last $k$ splits unresolved

Write $n=j+k$, $q=2^j$ and $h=2^k$. Each terminal has a
[table at depth $j$](BranchNested.lean), [unique up to agreement](BranchLeaf.lean).
Write $\pi$ for taking that ancestor. Hold $U$ fixed, let $Y=\pi(U)$,
and let $A$ range over the continuations of one earlier context $a$.
The [range calculation](BranchFill.lean) gives the following equality
up to entrywise agreement.

$$
\{A\star U:\pi(A)=a\}=L_h(a\star Y).
$$

Composition gives inclusion. For the converse, start at any one
continuation and move its output to the specified terminal by a
return to the unit at depth $k$. Applying that same return to the
context keeps its earlier table $a$ fixed.

| What must the earlier context support? | Necessary and sufficient condition |
| --- | --- |
| [One choice per earlier context](BranchCommonWitness.lean), valid for every continuation | Some table $Z\in L_q(R)$ has every terminal below it accepted. |
| [Every answer on submitted candidates](BranchCheckSupport.lean) | For each $Z\in L_q(R)$, all terminals below $Z$ agree on the answer. Different subtrees can give different answers. |

In the first row even **one** earlier context with a common witness
forces a passing subtree, by the range equality. Conversely fix such a
$Z$ once. For each $a$, solve $a\star Y=Z$ and [lift $Y$](BranchSection.lean)
through $k$ splits. A single orientation obtained from the datum works
throughout. The resulting candidate depends only on $a$. The lift is
a construction and need not be unique. In the second row the unit
context and the same range equality test the entire subtree over each
$Z$. If all checks descend and any candidate passes, this also gives
a choice.

For definite tests [the proof](BranchChoiceDecision.lean) either
constructs the rule or gives the following obstruction. For every
earlier context and every proposed candidate there is a continuation
that rejects it. The proof looks
for rejections below each earlier table and then looks for a table
with none. Both searches may use both children.

### Compare three questions from the same return

At depth $n+1$ choose a terminal $Z$ and an entry $Z(e,r)$. The
[entry and its reversal](BranchChoicePin.lean) illustrate the two
criteria without supplying a predicate from outside the datum.

* Ask for that entry in $A\star U$. Each context admits a witness.
  Two contexts can share one only if they agree. The entry fixes the
  entire product and the common factor cancels.
* Ask for the absence of that same entry. The first split suffices
  for choice. The child opposite the one containing $Z$ passes
  throughout. No fixed candidate works in every context, since some
  context takes it to $Z$. Checking submitted candidates still
  distinguishes every context. When $n>0$, the first split therefore
  suffices for choice while some checks need later distinctions.
* Fix a comparison table $S$ and take an entry of
  $Z\star(S\star Z)$ at the unit. On an output $V=A\star U$, ask
  for that entry of $V\star(S\star V)$. The
  [two-sided return](BranchReturnChoice.lean) accepts precisely the
  two roots of $Z^2$. Two contexts share a witness exactly when
  $B(A)=B(A')$, where $B(A)=A\star C(A)$. This is also the condition
  for agreement on **all** candidates. For fixed $A$, the only possible
  partners $A'$ are $A$ and $C(A)$ up to agreement. A rule for choosing witnesses
  therefore needs only the parent, and the paired reading recovers
  that parent by crossing back.

The last conclusion uses a [general fact](BranchSingleBlock.lean).
If the passing outputs form exactly one subtree, a shared candidate
forces the same earlier context by cancellation at that depth. Every
earlier context has a common candidate by the first criterion, and
every check descends by the second. Thus the pairing in the last
example is forced by the answer being preserved. The crossing itself
is reversible. The merge occurs in the paired reading.

### Start from a requested entry

We can remove the starting hit in the last example. Given a
comparison table $S$ and any requested position $(i,r)$, move row
$i$ through $S$ to obtain a row $x$. Let $p=[x,r]$ be the recovered
pairing. Form the table $H$ of pairs with that value. In row
agreement, $H(u,v)$ means $[u,v]=p$.
[The target calculation](BranchQuery.lean) proves, for every
same-view table $V$,

$$
(V\star(S\star V))(i,r)\quad\Longleftrightarrow\quad V^2=H.
$$

The crossing gives $S\star V^2$. Its requested entry reads $V^2(x,r)$.
A hit fixes the entire table $V^2$ by the pairing law. Conversely
$H$ has the requested contact. Changing the name of $x$ has no effect.

For a terminal at depth $n+1$, [test whether $H$ belongs at depth
$n$](BranchQueryChoice.lean) over the original parent. This reduces
to the direct entry test at $(x,r)$ and includes the vanishing pairing
case. If the test succeeds, lift $H$ once. If it fails, every candidate
fails. **One lift works across all requests, parents and depths.**
The candidate depends on $S,i,r$ and the fixed lift. The original
parent and depth determine whether it is eligible.

A further question on that same successful witness passes precisely
when it specifies the same target. The constructed witness therefore
preserves every other answer of the two-sided form, even when the
comparison table and both indices change. This does not require the
two possible witnesses to agree at their own entries. No general
predicate has been identified with these literal questions.

## What if all the requests are negative?

The paper asks how the support of checking a candidate compares
with that of obtaining one. In [the previous comparison](BranchCommonWitness.lean)
the question stayed fixed and the context varied. Here the input that
varies is the collection of prohibited entries. Both the entries and
the trees on which they act already occur in the original return.

Take a family of parents $L_d(R)$ with $d=2^n$, and consider their
children $L_{2d}(R)$. The unit question at column $j$ is

$$
q_j(U)=(U\star(Q\star U))(e,j).
$$

A set of columns $B$ asks that every $q_j$ with $B(j)$ be absent.
Write $\mathrm{avoids}(B,U)$ for this condition. A column has target
$T_j$ given by the pairing calculation above. A hit says exactly
$U^2=T_j$. [Every parent has a hit](BranchExclusions.lean), possibly
at several columns. The relevant unit of comparison is the parent,
up to table agreement. We count all its column names together.

### What survives the crossing?

[Take any definite, agreement-stable test $F$ of the parents](BranchExclusions.lean).
Forbid the columns whose target is an eligible parent rejected by
$F$. Each prohibition has a definite answer, including for targets
outside this family. For every terminal $U$ we have

$$
\mathrm{avoids}(B_F,U)\quad\Longleftrightarrow\quad F(U^2).
$$

The forward direction uses a positive entry of the square. The reverse
direction uses the uniqueness of its target. All roots of an accepted
parent pass. Every parent lifts. Thus existence and recovery of a
witness transfer in both directions.

Given $U$, [take any column where $q_j(U)$ holds](BranchSingleAnswer.lean).
For this family, checking the whole conjunction reduces to asking
whether that column is forbidden. The conclusion applies to a single
supplied candidate. Finding a hit and evaluating the prohibition can
themselves require work.

The [converse](BranchNegativeForm.lean) holds too. A definite,
agreement-stable test of the children factors through the paired
reading exactly when it can be presented by such simultaneous
negative requirements with a single column sufficient at each
candidate. A paired test descends to a definite question on parents,
which supplies the forbidden columns. For the reverse implication,
exchanging the two children leaves all the unit questions unchanged.

This explains a limit of the shortcut. A clean return through the
paired reading removes the final split, yet an arbitrary definite,
agreement-stable question can remain one level earlier.

### Which parents must be retained?

Take a definite, agreement-stable collection $H$ of parents. Two
inputs agree on $H$ when their prohibitions agree on every column
whose target is a retained parent. Two names of the same parent can
have different prohibitions on a general input. The single-column
property is proved for the particular inputs above.

A result depends only on $H$ if
every such change outside $H$ preserves that result. For witness
construction the **same rule** must return agreeing tables on those
inputs. The rule is required to succeed whenever any candidate passes.
Even on a negative input the output must be an eligible terminal.
For decision the required result is invariance of the existence
answer, with no bound on how it is obtained.

| Required result | Exact condition on $H$ | Smallest number of parents |
| --- | --- | --- |
| [Check a supplied $U$](BranchAnswerSupport.lean) | $H$ includes $U^2$ | $1$ |
| [Produce a witness on every positive input](BranchChoiceSupport.lean) | At most one parent is absent from $H$ | $2^n-1$ |
| [Decide whether a witness exists](BranchAnswerSupport.lean) | Every parent is in $H$ | $2^n$ |

For necessity, [start with every parent forbidden](BranchOneSurvivor.lean).
Release any one omitted parent, changing all its column names
together. The retained answers do not change. Existence changes, as
does the answer on either child of that parent. If **two** parents
are omitted, release just the first in one input and just the second
in another. Both inputs have witnesses. No candidate works on both.
This argument needs only inputs whose checks reduce to one column.

For sufficiency, [construct one rule by power induction](BranchUniformChoice.lean).
At a split a parent passes when at least one of its two roots passes.
[Use the recovered orientation](BranchRootChoice.lean) to take the
first root if it passes and the opposite root otherwise. The rule
respects agreement of parents and of all answers at the given level.
It also returns a terminal when all fail. Induction constructs the
operation for *all* tests at that depth together.

[Apply this rule first to the retained part](BranchRestrictedChoice.lean).
If no retained parent works and one parent is missing, take the
missing parent. On a positive input it must pass. With full support
and no passing parent the same construction returns an arbitrary
eligible parent. [Lift once](BranchChoiceSupport.lean) to obtain
the candidate. In the case of one missing parent, the rule cannot
certify its fallback from the retained answers alone.

[Deleting one parent](BranchDeletion.lean) moves the last index into
the vacated row when necessary. This gives an exact indexing by the
predecessor of $2^n$. [Each complement of one parent](BranchSharpSupport.lean)
is sufficient for construction and insufficient for decision. Every
sufficient support for construction contains such a complement.
At depth zero there is one parent, so no input information is needed
for the choice. Starting two splits beyond **any** recovered depth,
[one parent never suffices for construction](BranchSupportGap.lean).
The proof exhibits two other parents by the two exchanges and supplies
the unit itself as an example at each depth.

### The scope of the comparison

The lower bounds concern which changes in the input can affect an
answer. They hold even for inputs with the single-column verification
property. The positive constructions allow arbitrary prohibitions when
their combined answer is definite on these terminals.

The proof makes no assumption about how an input is supplied or how many
answers one internal operation may combine. In particular a global
dependence can coexist with a direct calculation. The passage from
$F$ to $B_F$ can carry the entire cost of evaluating $F$. The theorem
therefore leaves open whether the datum permits a direct construction
for the variable family whenever verification has small intrinsic
branching. A proof about retaining a fixed set of answers alone would
not settle that question.

## Can the whole-row return combine all the answers?

The original return clause supplies a table with the same views as
$Q$ or a table with no positive entries. We call these two possibilities
the **supplied form**. Only the first gives a reversible change of
rows. [ReadThrough](../profiles/RHViews.lean) itself can be written
down for any two relations. Its definition compares an entire row.

### What can travel together?

[Pool the positive entries](BranchJoined.lean) of any family of
tables with the same views as $Q$. Inclusion determines this relation
uniquely as the least one covering every member. The pool is blank
exactly for an empty family. It has the same views as $Q$ exactly
when there is a member and all members agree.

Write $A\star S$ for reading $A$ through $Q$ in $S$. Take $S$ with
the same views as $Q$. If the pool is $J$, a [positive entry](BranchJoinedRead.lean)
of either $J\star S$ or $J\star(S\star J)$ requires all members to
agree. The continuation makes the matching row live. Each member
then has two distinct contacts there. Those contacts pin the same
matching row, and a shared positive entry identifies whole tables.
Conversely, if the members agree and one gives the requested entry,
so does the pool. A match on a silent row alone gives no such conclusion.

### A local input with a global response

Fix any reference $T$ with the original views. For a requested cell
$(i,j)$, form its target $U_{ij}$ from the pairing before looking
at the prohibitions $B$. Write $M_B$ for the [following relation](BranchOverlay.lean).

$$
 M_B(i,j) \iff T(i,j) \ \lor\
  \bigl(U_{ij}\text{ is eligible and avoids }B\bigr).
$$

An ineligible target leaves the reference entry unchanged.
Otherwise only its parent $U_{ij}^2$ matters. For inputs with
[single-column verification](BranchOverlaySupport.lean) there is
a column $k$, fixed before $B$ is given, at which the extra term is
exactly $\neg B(k)$. The construction uses no existence test over
the passing terminals.

The target property identifies $M_B$ with the pool of $T$ and all
passing terminals. A single success brings its **distinct sibling**
with it. The two terminals have the same square, so they answer
every prohibition alike. This works for every reference, including
one that agrees with a passing terminal.

| State of the family | $M_B$ | $M_B\star S$ | $M_B\star(S\star M_B)$ |
| --- | --- | --- | --- |
| No terminal passes | $T$ | $T\star S$ | $T\star(S\star T)$ |
| A terminal passes | No enlargement has the supplied form | Blank | Blank |

[The identities](BranchOverlayReturn.lean) hold for every probe $S$
with the original views. With $T=S=Q$, the unit contact of the
response is present exactly when all fail. The global comparison
takes place in matching the entire row. On a positive instance the
intermediate $M_B$ lacks the same views that guarantee an inverse.

For the smallest example, take one split over $Q$ and reference $Q$.
The two [roots](BranchAdditive.lean#L42) are $Q$ and the compact table
$\mathrm{Links}\,K$, up to agreement. They differ at $(e,e)$ and
both square to $Q$. Use the [two inputs](BranchOneSurvivor.lean)
that first forbid and then release the only parent. On the first
input the pool and its return both equal $Q$. On the second the
pool is $Q\cup\mathrm{Links}\,K$. Each of its two members admits a
reversible crossing separately, yet the pool gives a blank return.
This is already a failure of the proposed common route at one split.

### Could another table carry the same answers?

Require a replacement to have the supplied form and to reproduce
the two-sided responses on the **unit row of the unit probe**.
[These responses already fix every probe](BranchNamedReturn.lean).
If all fail, the replacement must agree with $T$ or its crossing
$C(T)$. Either orientation works. A [single common positive unit
response](BranchSharedProbe.lean) identifies the square. If a terminal
passes, every replacement is blank. For arbitrary prohibitions the
exact criterion for a blank replacement is double negation of
existence. [For definite combined answers at a doubling depth](BranchRestored.lean)
the earlier witness rule removes the double negation. The concrete
replacement $M_B\star Q$ then gives $T$ or the blank table.

The [support test](BranchReturnSupport.lean) lets the retained
parents depend on the input **and on the particular contact**.
Start with the constructed input on which all fail. Every replacement
rule that works on all single-column inputs gives a live table here.
Pick *any* positive entry of that table. If agreement on a definite,
agreement-stable set of parents preserves that entry, then the set
contains every parent. Releasing just one missing parent makes all
replacements blank. Full support suffices for $M_B\star Q$. A
different rule could use irrelevant columns to change its orientation.

[Composition](BranchKeptContact.lean) gives a way to trace such a
contact. For factors of the supplied form, one incoming contact on
each side suffices to preserve a positive product entry. The union
of their supports therefore suffices. In a positive two-sided reading
of one varying table against a fixed probe, preserving a single
positive unit-row entry of the varying table preserves all its probe answers.

### Build the same response from the actual splits

[Ask which supplied tables satisfy $A\star A=A$](BranchRepeatable.lean).
Cancellation forces a live one to be $Q$. The blank table is the
other possibility. Their product has a positive unit contact exactly
when both inputs have one. This gives the two values and their
composition law directly from the return operation.

[Construct one rule before receiving any prohibitions](BranchCombine.lean).
With one split remaining, take any positive unit contact $j$ of the
parent. Keep $Q$ at that leaf when $B(j)$ holds and leave it blank
otherwise. Higher up, compose the two results from the distinct
children of the same parent. This uses every split of the parent
tree. No instruction in the construction asks whether a witness exists.

[Every permitted choice](BranchCombineSound.lean) of contacts and
order gives the same answer on the single-column inputs. A blank
product has a blank factor, and tracing that factor yields a
passing terminal. The unit survives exactly when every terminal
fails. [The result agrees entry by entry](BranchCombineReturn.lean)
with $M_B\star Q$ for reference $Q$. This second derivation needs
neither the previous witness rule nor its decision theorem.

The binary construction uses the supplied form throughout. A blank
result is still irreversible. The comparison leaves open whether
all ways of finding a witness must use the same splits and what
intrinsic branching the whole-row test requires.

## What survives a reversible product?

Take the same $d=2^n$ parents over a table $R$ and their $2d$ terminal
children. A test $F$ on the parents respects entrywise agreement and
gives a definite answer at each parent. [Forbid the columns](BranchExclusions.lean)
whose targets fail $F$. Exactly the children of passing parents survive.
This gives us two questions about **the same input**. Does any child
survive? Can the output supply one when it does?

Call a table live here if it has the views of $Q$. Each such table
has an inverse for $\star$. Multiplying live tables therefore allows
a common factor to be removed. Several inputs might still yield the
same output.

### Which operations does the comparison cover?

At a parent $A$ let the answer $F(A)$ choose between two fixed live
tables. Compose such tables and constants in any order, with repetition
allowed. The [test for this form](BranchFactorization.lean) requires
live outputs and compares **two inputs at once**. At each parent
independently, keep the two answers or swap them, changing $F,G$ into
$H,J$. For all such exchanges require

$$
W(F)\star W(G) \simeq W(H)\star W(J).
$$

Here $\simeq$ means entrywise agreement. Every local factor passes
this test. [Commutation and regrouping](BranchShuffle.lean) pass it
to a product. Conversely, [turn on just one parent](BranchNewFactor.lean)
starting with the empty input. The transition from the empty input's
output to this new output multiplies by the same table whenever that
parent is added to **any** input missing it. [Release the parents one by
one](BranchInputChain.lean) and this reconstructs the entire operation
up to agreement on definite inputs. The order of release is free.

### How small can the set of outputs be?

A detector returns the empty input's output exactly when no parent
passes. Suppose two nested inputs have the same output. Exchanging
their common part with an empty input and cancelling shows that the
difference has the empty input's output. [The inputs therefore agree](BranchNestedInputs.lean)
at every parent. Along the increasing chain from none to all, each
step must have a different output. That gives $d+1$ distinctions.

[An actual product](BranchLiveProduct.lean) realizes the bound.
The unit $e$ and its recovered sum $t=e+e$ give two live tables
with unit-row scales $1$ and $2$. Use the first for a failure and
the second for a success. At each split compose the results of
the two children. The unit-row scale of the result is a power of
$t$. [Composition adds the exponents](BranchMarks.lean), and the
exponent runs from zero through $d$. Every value occurs on the
chain. [This gives exactly $d+1$ outputs](BranchOutputCounts.lean).
The original return at the unit has a positive entry precisely when
no terminal survives. For distinct parents, allowing either one alone
gives the same output. The decision survives, but the location of the
passing parent is lost.

### When can the output also supply a witness?

A single rule must work from **any representative** of the output,
without consulting the input again. Suppose two inputs have equal
outputs. [Remove their intersection](BranchAnswerRecovery.lean).
The two remaining parts are disjoint and still have equal outputs.
If one had a passing parent, detection would require a pass in the
other. The rule would have to supply a common passing parent, which
is impossible. Hence the original inputs agree on every parent.

Conversely, if the output distinguishes all answer patterns,
collect the parents that pass for some definite input giving this
output. On an actual output that test agrees with the input on
every parent. The earlier witness rule now applies, and [lifting
the parent](BranchLiftOutput.lean) gives a surviving terminal.
This existence proof does not bound the work of decoding.

[All patterns are realized](BranchAllAnswers.lean). Starting with a
single value, let the next parent leave the exponent unchanged or
add the size of the current interval. [Both halves occur](BranchDoubleRange.lean)
because the new answer can change independently of all previous
ones. Each new parent therefore doubles the output range. Every
detector of this form that also supplies a witness has exactly $2^d$
distinguishable outputs. The construction gives one such product.

### Through the opposite and back

[Pairing](BranchAcrossProduct.lean) an output $U$ with its opposite
gives $U\star C(U)$. Two outputs coalesce precisely when they agree
or are opposite. The tables used for both constructions have diagonal
contacts, so [pairing preserves their distinctions](BranchAcrossSize.lean).
For any operation passing the exchange test, its paired output passes
the same test. The bounds apply directly to that output if it detects
emptiness.

### How much can the crossing erase if only a witness is needed?

Drop the requirement to detect failure. The rule still supplies a
parent on the empty input, where any eligible parent will do. Call
that parent $A$. [The output and the answer at $A$](BranchOneBit.lean)
together determine **every** parent answer. To see why, again
cancel the common part of two inputs giving the same output. If
one difference contains a passing parent, the other has none.
Both now give the empty input's output. The rule must therefore
return $A$ for the nonempty difference, so the two original answers
at $A$ disagree. [Holding the answer at $A$ fixed](BranchFixedBit.lean)
forces at least $2^{d-1}$ outputs.

[This bound can be attained for any chosen $A$](BranchWitnessReturn.lean).
Record all the other answers by [positive powers](BranchLocalInterval.lean).
Use the answer at $A$ to [leave the result alone or cross it to
its opposite](BranchSignOutput.lean). The unpaired table distinguishes
every input pattern. Pairing erases precisely the distinction at $A$.
[Read the retained answers](BranchPartialWitness.lean) and take a
passing parent from them if possible. Otherwise return $A$. That
works whenever any parent passes. The empty input and the input
passing only $A$ now have the same output, so detection fails.

| Parents $d$ | Detection | Witness alone | Detection and witness |
| ---: | ---: | ---: | ---: |
| 1 | 2 | 1 | 2 |
| 2 | 3 | 2 | 4 |
| 4 | 5 | 8 | 16 |
| 8 | 9 | 128 | 256 |

Each column gives the smallest number of distinguishable paired
outputs for that requirement. The constructions differ. With one
parent a witness rule can always return a child of that parent,
while detection still has to distinguish two possibilities.

[The comparison](BranchReversible.lean) counts outputs across inputs.
It does not establish how many branches must be visited to create
one output. In particular, a later choice of which subtree to read
could depend on an earlier answer. The exchange identity for one
product supplies no such restriction on successive choices.

## What changes when one return directs the next?

[The complexity paper](../../papers/determining-algorithmic-complexity/tex/main.tex#L291)
asks what it takes to find a witness given a way to check one. We
can now compare three readings of the same family. How many answers
guide a path? How many final results can be distinguished? Which
parent answers supplied the comparisons on the path?

Let $d=2^n$. Keep the family of $d$ parents, the $2d$ terminal
children and the same simultaneous prohibitions. When a witness alone
is required, any eligible terminal is allowed if no witness exists.
A report must distinguish that case too.

| Requirement | Least binary depth | Distinct results attained | Parent answers required on total rejection |
| --- | ---: | ---: | ---: |
| Check a supplied terminal | $1$ | $2$ | Its parent |
| Supply a witness when possible | $n$ | $d$ | At least $d-1$ |
| Supply a witness and distinguish failure | $n+1$ | $d+1$ | All $d$ |

The first row uses the [earlier single-column check](BranchSingleAnswer.lean).
For the final column, keeping the answers on a set must preserve
the result under every change outside that set, starting with the
rejecting input. The construction attains the stated support sizes.

### How does a reading select a path?

[Build both products and the choice together](BranchWalk.lean).
At a leaf the candidate is the parent itself. Its product factor
is the unit table on failure and a table acting by the doubled
unit on success. At a split the two children are the distinct
roots of the same table. Compose their products for the product
at this node. To select a candidate, ask just the original unit
question of the first child's product $B$,

$$
(B\star(Q\star B))(e,e).
$$

[A positive entry means that entire child has no pass](BranchReadEmpty.lean).
Continue in the other child in that case. When the entry is absent,
continue in the first child. Only one child supplies the next
candidate. The tree clauses contain the actual product and question.
[Their meaning is derived](BranchWalkReads.lean) before it is used
to prove that the path [supplies a witness](BranchFollow.lean).

For four parents in two pairs, two answers guide the path. If no
parent passes, the first answer uses the two parents of the first
pair. The second uses the first parent of the second pair. The
last parent becomes the candidate. A third answer at that parent
distinguishes total rejection from a pass there alone.

### Why can no shorter binary path suffice?

[Binary depth](BranchReturn.lean#L1287) records a sequence of
two-way choices. The two continuations may ask different questions.
For the lower bound each question need only give a definite answer
on the inputs at issue. The depth does not charge for producing
that answer. A shorter path can repeat its result to fill the
remaining depth.

[Record the answer to a question](BranchReport.lean) by choosing one
of the two roots of a table. Squaring restores the table. Agreement
of the chosen roots recovers both agreement of the old tables and
agreement of the answers. Thus every history of depth $h$ can be
[recorded over the unit](BranchHistory.lean) among $2^h$ tables,
and histories that agree cannot have different results.

Release each parent in turn as the sole passing parent. Any two
different releases require different histories, since no terminal
can lie over both. A separate failure indication requires a history
for the empty input as well. The same singleton comparison applies
to the returned tables themselves. Equal results must supply the
same witness for both inputs. [This forces at least $d$ or $d+1$
histories](BranchHistorySize.lean). The [order of the recovered
counts](BranchDepthOrder.lean) gives the lower bounds on depth.
[The walk attains them](BranchFollowDepth.lean) by reading one bit
per split and, for the report, the answer at the returned parent.

### Which distinctions survive the round trip?

Use the last answer to choose one of the two children of the
selected parent. The resulting report is itself an eligible terminal.
It passes the original prohibitions exactly when any terminal passes.
There are [exactly $d+1$ reports](BranchReportSize.lean), one for
each possible passing parent and one for failure.

[Pair the report with its opposite and cross back](BranchReportReturn.lean).
The result is the selected parent. It can still supply a witness.
The empty input and the input passing only the fallback parent give
the same parent and opposite reports. This is the precise distinction
lost in the round trip.

The full report [satisfies the product exchange law exactly at depth
zero](BranchReportExchange.lean). Above that depth, consider the
all-passing input and the input passing only the parent selected on
that input. Their reports agree, although their answers differ.
A detecting product that supplies a witness would have to distinguish
those two inputs. This explains why successive binary readings can
give fewer final results than a single product.

### What did those binary answers depend on?

[Follow the requested products](BranchVisited.lean). At each visited
split include the parents of the first subtree, together with those
used on the continuation actually taken. If the inputs agree on this
set, the chosen parent and the entire set remain unchanged. At total
rejection it contains exactly the parents other than the fallback.
[The final check](BranchLastRead.lean) supplies the missing answer.

[The necessity argument](BranchRequiredReads.lean) works for any
result from which one can select a witness, including a result
obtained by a different sequence of questions. If an unobserved
parent alone starts passing, the old output still has to serve.
Consequently the only possible omission is the parent of the old
choice. When failure has to be distinguished even that omission
is impossible.

This identifies two distinct scales on one construction. The
number of answers on a path grows by one at a split. The number of
parents underlying those answers on total rejection grows with the
whole family. No step assigns a unit cost to a whole-row comparison
or proves that its inputs must be produced by visiting them separately.

## Can a single crossing combine separate parent answers?

Fix the same $d=2^n$ parents above $R$. An input $F$ assigns a
definite answer to each parent, unchanged under agreement of tables.
Let $W(F)$ be the table offered for a return. Test two requirements
on this **same** map.

* The [entry test](BranchReturn.lean#L1478) asks, for each $F,i,j$,
  whether there is a parent $A$ such that every $G$ agreeing with
  $F$ at $A$ gives the same entry at $(i,j)$. No rule for finding
  $A$ is assumed. Different entries and different inputs may use
  different parents.
* The [supplied form](../polarization/RHPolarSelection.lean#L46)
  asks whether $W(F)$ has the original views or is blank, for
  every $F$. This is a condition on the shape of a table. It does
  not imply that the table solves any particular return equation.

### How can one parent work for every entry?

[First fix one entry](BranchFixedCoordinate.lean). Choose the
parent $A$ that fixes its answer when all parents reject. At any
other input, either $A$ still fixes that entry or a different
parent $B$ does. In the latter case turn $A$ off, preserving $B$.
Both descriptions now apply to the modified input. Thus the
entry already has its original all-rejecting value. Comparing
two inputs agreeing at $A$ proves that $A$ works everywhere for
this entry.

[Now compare different entries](BranchSuppliedCells.lean). Suppose
one endpoint, all on or all off, gives a live table. Choose a
positive contact there. Its parent $A$ preserves the contact and
hence the whole table by [identification](BranchScale.lean).
For an entry controlled by a different $B$, force $A$ to its
endpoint value while leaving $B$ unchanged. The entry keeps its
value but must now equal the endpoint entry. Such an entry is
constant. If both endpoints give blank tables then every entry
is blank, since it agrees with one of the endpoints. This also
explains why permitting blank tables does not evade the result.

The [converse and explicit construction](BranchTableSwitch.lean)
give the actual table at every input. Fix the tables obtained
at the two endpoints in advance. Select the first when $F(A)$
holds and the second otherwise. This reproduces $W(F)$ entry by
entry. For a definite reading determined by $A$, the [unit table
and the first doubling mark](BranchUnitBit.lean) provide live
representatives for the two answer values.

### What comes back through the two coordinates?

Write $C$ for crossing both coordinates to their opposites, and
$P(U)=U\star C(U)$ for pairing. For every live $U$ the [joint
reading](BranchPairedUnit.lean) gives

$$
 C(P(U)) = U\star U, \qquad
 C(P(U))(e,e) \iff (U\star(Q\star U))(e,e).
$$

The table $P(U)$ is live. Thus the comparison after crossing back
and the original two-sided unit query read the same bit. [Any
definite reading](BranchTableRead.lean) that respects agreement of
the whole supplied table can be realized this way under the entry
test. All these descriptions are equivalent to dependence on one
fixed parent. Realizing the bit may require a different live table.
Pairing the original table can identify two orientations of a witness.

[Compare two ways of answering whether every parent rejects](BranchCompareInputs.lean).
Both use the same query at the same unit, for the same inputs.

| Input to the query | Passes the entry test | Has the supplied form |
| --- | --- | --- |
| Pool of passing contacts over $Q$ | Always | Exactly on total rejection |
| Product of live factors | Exactly at depth zero | Always |

The [pool](BranchOverlayLocal.lean) either keeps a reference entry
or tests the square of one eligible target. The product composes
several such local decisions. After a split there is no third
representation satisfying both requirements and answering this
question on every input. [A singleton away from any proposed
parent](BranchEmptyFixed.lean) distinguishes it from total rejection.

### How many of these crossings are needed?

For the [paper's verification question](../../papers/determining-algorithmic-complexity/tex/main.tex#L291),
fix an eligible terminal $U$ at the next depth. Its [square](BranchProjection.lean#L50)
is a parent $A$. The [exclusion identity](BranchExclusions.lean#L91)
says that $U$ passes exactly when $F(A)$ holds. The [parent query](BranchScanPrefix.lean#L89)
and [paired realization](BranchPairedUnit.lean#L55) therefore give
one crossing for this check. Eligibility is fixed here. This says
nothing about validating arbitrary proposed tables or the work of
forming the presentation of the input.

[At each step](BranchScanCross.lean), take a definite binary reading
of a table meeting both requirements. Its answer may determine the
next comparison. Early stops are allowed. The depth bounds the number
of successive comparisons.
Converting a whole-table reading to the paired comparison preserves
the output and this bound in both directions.

| Task on the same $d$ parents | Least depth with both requirements |
| --- | --- |
| Produce a terminal whenever possible | $d-1$ |
| Detect failure, even without producing a witness | $d$ |
| Produce a terminal and distinguish failure | $d$ |

[Follow total rejection](BranchScanSupport.lean). At each step
[include the one controlling parent](BranchExtendSupport.lean)
only if it is new. Changing answers outside this set leaves the
result unchanged. [A witness](BranchCertificateDepth.lean) allows
one omission, its fallback parent. [Failure alone](BranchScanFailure.lean)
allows none, since turning on a missing parent must change the result.

For attainment, [add parents one at a time](BranchScanPrefix.lean)
in the recovered indexing. With [one omitted](BranchScanWitness.lean),
use that parent as the fallback. With [all included](BranchScanReport.lean),
return the positive tag of a passing parent on success and the
opposite tag of the fallback parent on failure. Squaring
recovers the parent on any agreeing representative. The same report
therefore handles both requirements, including when $d=1$.

The [joint theorem](BranchScanReturn.lean) transfers the bounds
and both constructions back to the simultaneous prohibitions
`forbid d R F`. The entry test is the choice under examination. It
holds for the elementary factors and fails for the composed product
above at positive depth. A law that forced the test on every
intermediate would exclude a construction already present in the
datum. What remains is to determine which compositions can share
the work of obtaining the parent answers and what the datum forces
for those compositions.

## What does reuse change when forming the product?

For eight parents, the three answers that guide a walk can refer
to products of four, two and one parent factors. A product that
compares all eight at once has a different structure. Its first
layer combines four pairs. Its second combines two pairs of
results. Its last combines the remaining two tables. That is
seven binary combinations in three layers. Could the same result
be recovered with fewer combinations by retaining and reusing
intermediate tables?

### What counts as a combination?

The first tables each depend on at most one parent. This is exactly
what the preceding [entry comparison](BranchSuppliedCells.lean)
forces for tables of the supplied form passing that test. For the
lower bound we even allow any initial table determined by one
parent. A constant table qualifies over an inhabited family.

A [binary combination](BranchReturn.lean#L1674) takes two available
tables. Equal inputs must give equal outputs on every pair of
presentations. This includes the recovered product and allows any
other operation with the same dependence on two tables. All earlier
results remain available. A reading depending only on a single
available table needs no **additional binary** combination.
This last convention concerns dependence. It gives no bound on the
work of evaluating such a reading. In particular, the proof does
not assign a runtime to a whole-row comparison or to a decoder.

The [layer comparison](BranchExpandLayers.lean) takes two results
from the preceding layer. They can be the same result. The initial
tables have depth zero. [Concatenating two sequences](BranchJoinTwo.lean)
retains the first result while forming the second. This converts
$h$ layers to a sequence of $2^h-1$ combinations by expanding
both sides. The proof uses the doubling power of the recovered
unit and compares counts by agreement of rows.

### A common support is both necessary and sufficient

The [equivalence](BranchJoinExact.lean) holds for **any output
table** on an inhabited family, including outputs without the
original views. For a recovered count $k$, the following three
tests agree.

1. A sequence of $k$ binary combinations with reuse gives the output.
2. Agreement on some fixed set of at most $k+1$ parents determines
   the entire output on all inputs. This set has a recovered indexing.
   Membership respects table agreement and is definite at each parent.
3. A product of $k+1$ live factors, each controlled by one parent,
   carries the output through pairing. The product uses the recovered
   marks. Agreement after pairing determines the requested output.

The [support proof](BranchJoinSupport.lean) works backward. Begin
with the final reading. At the most recent combination, several
required readings may come from the very same new table. Replace
each of them by its first input and [add the second input once](BranchReuseBundle.lean).
Agreement on these tables recovers all the requested readings
together. Each step adds at most one place. [Collecting their
parents](BranchBundleSupport.lean) counts a repeated parent only once.
This argument does not assume an unshared tree of operations.

For the converse, [take the indexed support](BranchIndexBundle.lean).
If there is room to spare, repeat an eligible parent. [Append a
new mark](BranchAppendMark.lean) by multiplying the old live table
by a factor that switches between a recovered mark and the unit.
The two resulting intervals of marks are disjoint. Agreement of the
new products is equivalent to agreement on both the new answer
and the old product. The [first factor](BranchFactorCount.lean)
already depends on just one parent. Each further factor uses
one binary product.

The [round trip](BranchMarkReturn.lean) works on this **same**
product. Crossing back from the paired table gives its square.
Two marked tables have equal squares exactly when they agree.
Consequently the paired table and the product determine each other
up to agreement. This proves preservation of all the required
distinctions. The theorem permits a separate reading of that
information to supply the requested output.

### What does this give for the simultaneous prohibitions?

Keep the presentation `forbid d R F` fixed throughout the comparison.
In the [joint theorem](BranchSharedReturn.lean), $d=2^n$ and $p+1=d$.
The columns give separate minima for the same output. They allow
separate constructions to attain the two bounds.

| Required result | Binary combinations | Layers |
| --- | --- | --- |
| Distinguish failure from every success | $d-1$ | $n$ |
| Choose a terminal and distinguish failure | $d-1$ | $n$ |
| Choose a terminal whenever possible, $n\ge 2$ | $d-2$ | $n$ |
| Choose a terminal whenever possible, $n=0$ or $1$ | $0$ | $0$ |

The [first lower bound](BranchSupportCount.lean) uses the all-off
input and the singleton at each parent. Every omission would hide a
success. [The walk product](BranchWalkLayers.lean) attains both
bounds using actual whole-row products and the unit query. At
[the full depth](BranchFullCapacity.lean) every output determined
by the parents fits the same two bounds. The two halves can each
be represented by a table that distinguishes their answers.

For the last two rows, start with a witness report carrying every
answer. Its paired output forgets exactly one parent, which may be
chosen in advance. Total failure and success only at that parent
now agree. A common reading of those equal outputs supplies one
terminal that must work on the singleton input. On total failure
no terminal can work. For this output [the smaller support suffices](BranchAfterPair.lean).
Every retained parent is necessary. The [layer bound](BranchShortLayer.lean)
says that a shorter route for a witness forces $p=1$ and depth zero.
In particular, with eight parents, the best witness result takes
six binary combinations and still needs three layers. These bounds
compare ways to obtain the two outputs separately. Applying pairing
to an already computed report does not undo the work spent on it.

A single crossing can therefore preserve the information of many
branches. The amount of branching needed to assemble the table and
the number of layers it occupies can grow differently. These
comparisons leave open which operations and readings can be
evaluated at low intrinsic cost. In particular the bound on binary
combinations alone does not measure the interior of a reading.

## What has to come back through the pair?

Write $C$ for the opposite constructed from the two coordinates, and
$P(U)=U\star C(U)$ for the paired reading. Reversing the coordinates
recovers $C(P(U))=U\star U$. This gives a precise test for the proposed
round trip.

[One section](BranchPairedSection.lean) works on every live table.
Given $T$, take the oriented root of $C(T)$ and call it $s(T)$. Then
$P(s(T))=T$. If $T$ agrees with $P(U)$, the recovered table $s(T)$
agrees with $U$ or with $C(U)$. The proof obtains the orientation from
the same selected faces as before.

An operation $H$ on live tables can be recovered from **any
representative** of the paired reading exactly when it respects
agreement and

$$
H(U)=H(C(U)).
$$

Necessity follows by offering the same reading to the proposed
recovery rule twice. For sufficiency use $H(s(T))$. Squaring has a
direct recovery rule, namely $C$. Recovering the entire original table
is impossible even on the unit and its opposite. The section proves
that the operation is well defined on the paired data. Evaluating
$H$ on a recovered representative could still require substantial work.

### When is the candidate known?

The [paper's verifier](../../papers/determining-algorithmic-complexity/tex/main.tex#L291)
receives the candidate with the input. Here $F$ gives definite answers
on the $d=2^n$ parents over a live base $R$. The simultaneous
prohibitions from $F$ accept a proposed terminal $U$ just when
$F(U\star U)$ holds. [One fixed pair of tables](BranchUniformCheck.lean)
works across all depths, bases, inputs and eligible candidates.
The answer at $U\star U$ selects one of the two. Its paired reading
gives the answer at the unit. Paired outputs for different candidates
and inputs agree exactly when their answers agree.
[Both outcomes occur](BranchKnownCheck.lean) for each candidate.

Now let $F$ cross first and supply $U$ later. The returned table
$W(F)$ has to support a single test on the returned table and $U$,
without consulting $F$ again. [This is possible](BranchCommonCheck.lean)
exactly when agreement of outputs forces agreement at every parent.
For necessity, test one oriented child of each parent. Conversely,
use the predicate that some compatible input passes at $U\star U$.
On an actual output all compatible inputs give the same answer.
This construction establishes logical recoverability. It gives no
bound on evaluating that predicate.

[Pairing an output](BranchCheckOpposite.lean) preserves this ability
exactly when the ability was present before pairing and inputs with
opposite outputs agree at every parent. This tests invariance on
the actual range. It allows a product that never returns two
opposite tables.

### How deep must the common record be?

[The comparison](BranchVerificationReturn.lean) keeps the same
prohibitions and the same terminal tests throughout.

| Task | Exact requirement | What is counted |
| --- | --- | --- |
| Check a supplied terminal | 1 | Answer at its parent |
| Preserve all checks for a later terminal | $d$ | Definite binary answers along a path |
| Preserve all checks after pairing a record over the unit | $d+1$ | Depth in the tree over the unit before pairing |

For the second row even an arbitrary definite binary question is
allowed at each step. A path of depth $h$ can be recorded among
$2^h$ tables over the unit. Each of the $d$ parent answers can vary
independently. Thus the $2^d$ answer patterns must have distinct
records. A pattern may initially have several representatives.
[Counting with a relation](BranchImageRelation.lean) avoids choosing
a global representative. [The count remains valid](BranchAnswerImage.lean)
after restricting the inputs in any way that leaves at least one
representative of each pattern.

[At depth $d$](BranchAnswerCapacity.lean) every table in the level
must occur. To see why, [delete a common member](BranchFullSubset.lean)
from two equally indexed families, one contained in the other, until
the desired member is found. If any pattern had two different records,
one could be excluded while retaining a representative for every
pattern. Coverage would then force the excluded record to occur.

[The lower bound](BranchCheckDepth.lean) is attained by a path of
actual paired questions. [Fix the answer at the last parent](BranchSupportPrefix.lean)
in each of the two possible ways and obtain the two shorter paths.
The answer at that parent selects between them.
[The resulting path](BranchCheckPath.lean) returns the same output as
a paired product of marks. That product can answer every check and
supply a passing terminal whenever there is one.

### Where does the extra split go?

At minimum depth [every record has an opposite](BranchFullOpposite.lean)
in the same level. The two correspond to different patterns and give
the same paired table. The proof [finds a terminal](BranchCheckDifference.lean)
on which the two inputs disagree by testing each directed difference
at the parent supplied by the witness rule. In particular, the
opposite of the all-failing record comes from an input with a passing
terminal. [Pairing these records loses even the decision](BranchCheckRecord.lean).

[One more split is necessary](BranchPairedCapacity.lean) for a record
over the unit that must survive pairing. It also suffices. Take the
[oriented child](BranchProtectRecord.lean) of each original record.
Reversing the paired child recovers the original record entry by
entry. No new parent answer is asked. With two parents there are
four patterns. All four records at depth two are used, and pairing
identifies them in twos. At depth three the four chosen children
remain distinguishable after pairing.

This last bound concerns the levels over the unit. The marked product
above uses a different family of tables. The proof gives no reason to
require every crossing to use the levels over the unit. It also
distinguishes preserving all later checks from deciding whether a
pass exists or constructing a single witness.

## Can different questions lead to different products?

Consider the same $d=2^n$ parent answers and the same simultaneous
prohibitions. A path can form a table from two available tables,
ask a question about one available table, then use that answer to
decide **which table to form next**. Prior tables remain available
in both continuations. This permits both reuse and different work
in the two branches.

There are two counts on a path. The first counts all combinations
and guiding questions. The second counts just the guiding questions.
They count occurrences in the diagram. No ratio of the costs of the
two operations is assumed.

[The joint result](BranchInterleavedReturn.lean#L130) gives both
minima together. Each row has one construction attaining both
entries. The lower bounds also hold if different paths stop early.

| Required result | Combinations and questions together | Questions |
| --- | ---: | ---: |
| Check a supplied terminal | $1$ | $1$ |
| Decide whether any terminal passes | $d$ | $1$ |
| Supply a witness when possible | $d-1$ | $n$ |
| Supply a witness and distinguish failure | $d$ | $n+1$ |
| Preserve every later check | $d$ | $d$ |

For example, with eight parents the witness path combines three
times to form the first product of four parents, then asks one
question. In the chosen half it combines once to form the next
product of two and asks again. The last question uses a single
parent. The path has four combinations and three questions. One
further question gives a terminal report that also distinguishes
failure. The one-question decision combines seven times before
asking whether the whole product has an empty set of passes.

### Which paths are compared?

The [two path clauses](BranchReturn.lean#L2156) start from any table
determined by one parent. This includes each supplied table passing
the earlier entry test. A combination may be **any** table determined
by the two arguments. A question may be any definite binary result
determined by one available table. Dependence is required over all
definite inputs on the given family, including at nodes reached only
on some of those inputs.

Each leaf returns a fixed table. To select between two different
returns, the path must ask a question. The earlier comparison of
[products alone](BranchJoinExact.lean) permits returning a stored
table directly. This explains why a one-question decision here
counts a final question after the product has already been formed.

The exact construction uses both counts in full. For the lower
bounds, a constant leaf can leave any amounts of the two allowances
unused. In particular the two continuations after a question can
have different lengths. [Exact paths satisfy these bounds](BranchRunBound.lean).
When comparing upper bounds, subtracting one from the other need
not give the number of combinations on any one path.

### A necessary comparison at each input

[Fix one input and follow its answers backward](BranchRunBundle.lean).
At each question, retain the table that fixed its answer and the
tables required by the chosen continuation. Agreement on those
tables forces the same answer, hence the same continuation and the
same output. Undo a combination using the earlier substitution
for shared results. This adds at most one place, no matter how
often the new table was used. Unused places at a constant leaf can
repeat an available table. Dropping the combinations instead gives
a sequence of binary questions, with a constant answer available
for any unused depth.

[Collect the parents](BranchRunSupport.lean) of the remaining tables.
At total rejection the input differing just at an omitted parent
would return the same result. To supply a witness, at most the one
parent of the fallback witness may be omitted. To distinguish
failure, none can be omitted. Independently, the history of guiding
answers must distinguish the singleton inputs for a witness and one
additional case for failure. [These two arguments](BranchRunLower.lean)
apply to the same output and allow the continuations to use different
tables. A [nonconstant answer](BranchRunNonconstant.lean) requires a
question, even with an arbitrary supply of tables.

### Attaining the two bounds on a single path

[Form the product of one half](BranchWalkJoins.lean) using only its
parents. [Append the question](BranchRunSplit.lean) about the
[paired unit entry of that product](BranchRunGate.lean). At each
split with $2k$ parents, this takes $k-1$ combinations and one
question before entering the chosen half. The other continuation
contributes nothing to this path. [The walk](BranchRunWalk.lean)
therefore gives a witness with $d-1$ steps including $n$ questions.
At a single parent both counts are zero. [The final question](BranchRunLeaf.lean)
chooses which child to return. The resulting terminal itself passes
exactly when any terminal passes. Its paired return recovers the
chosen parent.

[A supplied terminal](BranchRunCheck.lean) uses its parent directly.
[The decision](BranchRunDecision.lean) uses the full product and a
single question. When all later checks are required, the previously
proved history bound requires $d$ questions. [That bound is attained](BranchRunAll.lean)
without combinations. On an inhabited level, [exact paths using only
questions](BranchRunScan.lean) give precisely the earlier scans
through the paired reading.

### Can all the questions go through the two coordinates?

[Yes, at the same two exact counts](BranchRunRoute.lean). Whenever
a table is available, every reading determined by that table is
also available under these clauses. Encode a question's two answers
on the fixed live pair, then take its paired unit entry. Conversely
each such entry is a question about one available table. This
preserves the branch structure and result.

The last conversion uses the answer to form its two-valued table.
It gives no independent bound on obtaining that answer. The witness
walk has the stronger property that the guiding entry comes from
the actual subtree product. The bounds leave open the work inside
a reading, the cost of the interfaces and which supports must be
used by an arbitrary construction. They do not select the low-cost
scale of the paper.

## What if a question only works on its own branch?

An earlier answer can exclude some inputs. A later question may
depend on that exclusion to make sense at all. The
[local rules](BranchLocalAgreement.lean) require agreement only
among the inputs still possible at that point. A question has to
give a definite answer on those inputs. After it, each continuation
has its own set of inputs. A combination can be reused throughout
that continuation. No continuation needs a value on the other side
of the split. The initial readings and constant leaves are as above.

[The comparison](BranchLocalReturn.lean) gives two equalities for
**each returned table**. Write $k$ for the total allowance and $h$
for the allowance for questions. They bound the lengths of paths.
A shorter path may leave either allowance unused.

| Allowances held fixed | Ways of getting exactly the same possible outputs |
| --- | --- |
| $k$ alone | Local paths, asking parent answers directly, or the earlier scans using paired readings |
| Both $k$ and $h$ | Local paths, paths with every question defined on all inputs, or paths using a single orientation to protect every intermediate record |

The first line can use more questions than the original path.
The second allows combinations and reuse throughout. It requires
only the same upper bounds on the two lengths. Neither equality
requires an assumption about how a local test behaves elsewhere.

### Replacing a combination with a parent question

Suppose two tables about to be combined depend respectively on
parent answers $A$ and $B$. [Fix the answer at $A$](BranchFixParent.lean)
to either possible value. The first table is now constant. Thus the
second answer alone controls the combination and
[every later reading of it](BranchLocalCombine.lean). This still
works when both tables depend on the same parent. When the next
step is a question, [the same restriction](BranchLocalQuestion.lean)
makes the question constant. One reached input then fixes the
continuation for every input with that answer.

[Repeat on both sides](BranchLocalReduce.lean). The induction keeps
a map into the reached inputs and a controlling parent for each
available table after applying that map. For an input already giving
the fixed answer, every available table agrees before and after the
restriction. [Agreement propagates](BranchLocalAgreement.lean) to
the final output even if the path reuses the table many times.
[Conversely](BranchLocalScan.lean), a direct question can be made
through the paired reading, and a paired scan gives a path using
questions alone. The reduction itself never searches all inputs.

### A return that preserves both allowances

To keep $h$ as well, [record the answers](BranchLocalArchive.lean)
on the $d=2^n$ parents in the level of size $b=2^d$ over the unit.
Two records agree precisely when all the answers do, and every
member of the level occurs. [Masking the other answers](BranchLocalStore.lean)
gives a record for any definite collection of parents. Begin with
[single parents](BranchLocalStart.lean). At a combination keep the
[union](BranchLocalJoin.lean) of the two collections. Such a record
may contain more information than the original intermediate table.
It determines that table on all inputs reaching this point.

There is a subtlety at a question. An input outside the reached set
can share its record with a reached input. Assigning a fixed answer
everywhere outside could therefore break agreement. Instead ask
whether **some reached input with this record answers yes**.
[This is definite](BranchLocalResolve.lean) by testing the full
level of records with the earlier selection rule. Stability makes
the result independent of which input represents a record.
[On reached inputs](BranchLocalProbe.lean) the original question
and the new one agree. [Both continuations](BranchLocalSides.lean)
again have definite membership, including when one side is empty.

One [orientation](BranchLocalLift.lean) sends every such record $V$
to a child in the level of size $2b$. Pairing that child and reversing
the crossing gives $V$ entry by entry. Two transmitted tables agree
exactly when the original records agree. Every question reads a
transmitted record, and every combination uses two transmitted
records. [Extending the path](BranchLocalExtend.lean) preserves the
requested output at the root. [Forgetting the crossing](BranchLocalForget.lean)
and [restricting to reached inputs](BranchLocalRelax.lean) finish
[the reverse direction](BranchLocalExact.lean).

For example, with four parents a supplied terminal needs one
question. Existence can also be decided with one question, after
three combinations. Even allowing tests that work only on their
own branch, the total allowance for existence must be at least
four. A witness on positive inputs needs three steps including two
questions. Preserving all four answers for later checks needs four
questions. These are simultaneous minima in this comparison.

The record construction explains why reversibility alone cannot
establish a speedup. The level used in the proof has $2^d$ places,
and resolving a question there has no small work bound here. The
two lengths count combinations and questions. They leave the
internal work of a reading and the bridge cost in the
[paper](../../papers/determining-algorithmic-complexity/tex/main.tex#L250)
open. So does the question of whether all relevant operations
decompose into these initial readings, combinations and questions.

## Can rebuilding a supplied table bypass those bounds?

[Give a path an additional operation](BranchFreshAgreement.lean)
at any point. It may make a new table of the supplied form, live
or blank. For every reached input and every entry, some available
table must fix that entry on the reached set. The choice of table
can depend on both the input and the entry. The path may keep this
new table and every reading it determines. **Charge neither count**
for doing this. This tests whether these operations could invalidate
the bounds even if their internal work were ignored.

[Start from the entry test](BranchFreshStock.lean) on parent answers.
The earlier rigidity of supplied tables makes the initial readings
exactly the ones determined by a single parent. After a combination
the situation may have changed. The available tables can carry many
answers, and the reached set may have correlations between them.

[Apply the entry test after restricting the inputs](BranchFreshPull.lean).
Whenever each old table on the restricted inputs is controlled by
one parent, the same holds for each entry of the new table. The
supplied form is preserved. The earlier rigidity theorem now
applies again to the whole new table. This argument works at every
restriction used in [the reduction](BranchFreshReduce.lean). It
does not require a controlling parent for each new table on the
original, unrestricted inputs.

[At fixed total allowance](BranchFreshTotal.lean) this gives exactly
the same outputs as direct questions and paired scans. The number of
questions is a separate issue. [Discarding the source of every
question](BranchFreshHistory.lean) leaves a binary history.
[An agreeing output](BranchFreshDepth.lean) of that history must
still supply the same witness or checks. Without even one question,
[the result is constant](BranchFreshStop.lean).

[The five simultaneous minima](BranchFreshReturn.lean) are therefore
unchanged. [The final signal can be protected at both fixed
allowances](BranchFiberExact.lean) even with these extra tables.
The earlier [local equivalence](BranchLocalExact.lean) also routes
each intermediate record through the pair. Whether the extra tables
can always be removed while preserving both allowances remains open.

## What must survive a round trip?

Start with the [two roots of the same square](BranchWireBit.lean).
A paired reading forgets which root was taken. Choose a single
orientation from the marked solution. To read a root, compare it with
the oriented child of its square. Squaring and repeating this comparison
gives [one fixed sequence of binary questions](BranchWireDigits.lean).
At depth $h$ the answers agree exactly when the tables agree. This
works for every orientation satisfying the recovered laws. At depth
zero an empty sequence suffices.

Here is the distinction between a clean crossing and a shortcut.
Suppose the required output is $W$. If two inputs give agreeing
signals, their outputs must agree. [This is sufficient](BranchWireRecover.lean)
for one table decoder to recover $W$ at every representative of
every signal that occurs. It says nothing about the work of obtaining
the signal or evaluating the decoder. Before pairing, lift the signal
to the chosen child. [Crossing back](BranchWireSecure.lean) then
returns the signal itself. Pairing the two original children without
that lift would have lost their last distinction.

### Can an adaptive history keep more?

Put $b=2^h$. First allow arbitrary definite binary questions.
For any requested output the [following conditions coincide](BranchWireCapacity.lean).

* A history of $h$ answers gives the output up to table agreement.
* Some record with $b$ available values determines the output.
* A record at the doubled level determines it after pairing.
* A fixed sequence of $h$ readings of one record suffices.

For one direction, encode the successive answers in the two children
over each table. For the converse apply the same $h$ comparisons above
to the record. [The resulting questions can run](BranchWireRead.lean)
in any collection that already contains a table determining the record.
This last proviso matters for the cost of preparing it.

The size statement applies to [any indexed collection](BranchWireSize.lean)
with the recovered count $b$. Several names for agreeing tables give
one value. Matching indices [moves a record](BranchWireRecode.lean)
to any larger indexed collection without changing which inputs it
distinguishes. A smaller collection suffices precisely when the
required distinctions already fit.

### Can the same record meet both limits?

Fix $d=2^n$ possible parents over a live input $R$. A requested output
is visible here if it agrees whenever the two input predicates agree
at every eligible parent. If a record determines a visible output, the
record might still distinguish different presentations of one input.
[Select a value for each pattern](BranchWireStable.lean) by deletion
from the indexed collection of all patterns. The construction uses
agreement on that collection and requires no general choice rule.

Suppose $i$ binary combinations can form a table determining the output
and, separately, $h$ answers can express the output. Keep the support
from the combination proof. [Set all other parent answers to false](BranchWireMask.lean)
before evaluating the record from the second proof. This preserves
the requested output. The resulting record has both the original
size bound and the required support. Thus [one path](BranchWireJoint.lean)
can first combine $i$ times and then ask $h$ fixed questions. The same
preparation bound works when the record is lifted before pairing.

[Allow the extra supplied tables](BranchWireExact.lean) above and
leave total length unrestricted. For every output the exact test at
$h$ answers is visibility together with the size bound $2^h$. Whenever
it succeeds, $d-1$ preparations followed by $h$ questions suffice.
[The signal can run on any indexed carrier](BranchWireRelay.lean)
with at least $2^h$ values. For each carrier and requested output,
one decoder handles all representatives. The executed signal and
the table recovered after crossing distinguish exactly the same
inputs. An execution need not physically traverse the crossing.
The construction need not preserve the length of a shorter path
that interleaves questions and preparations.

### What has to come back?

For the same simultaneous exclusions, count how many distinct signal
values must be available before decoding. The [exact minima](BranchWireCost.lean)
hold separately on **every** indexed collection.

| Required return | Least number of values |
| --- | ---: |
| Check a particular supplied child | $2$ |
| Say whether any child succeeds | $2$ |
| Produce a child that succeeds whenever possible | $d$ |
| Produce that child and separate every success from the all-false input | $d+1$ |
| Answer all later child checks from the same record | $2^d$ |

For example, with four parents the counts are $2,2,4,5,16$.
Naming the child in advance allows the record to depend on that child.
Naming it afterwards forces the record to preserve every parent answer.
The supplied-check row has the order $\forall U\,\exists W$. It
does not assert a common low-cost procedure for all supplied inputs.
When no child succeeds, a producer alone may return a default child.
Separating every success from the all-false input forces one more
value. The [attaining report](BranchReportSize.lean) goes further
and uses the same signal for every failure. At $d=1$ the default
already solves production with no branching.

[The gap occurs at every scale](BranchWireGap.lean). For any $h$ take
$n=h+1$. Each supplied check and the existence answer fit the same
two available values, using separate records. No history of $h$
binary answers can produce a witness there. A path with $h+1$
answers does so. This compares answer counts with unrestricted
preparation. [The full theorem](BranchWireReturn.lean) supplies
the counts, a live child and one common orientation from the same
marked unit.

These results address the [paper's comparison of supports](../../papers/determining-algorithmic-complexity/tex/main.tex#L291).
A small answer may depend on many branches. When $d>1$, the two
values for existence do not make the decision a one-parent operation.
At $d=1$ the sole parent gives the answer.
What remains is to derive which preparations, readings and crossings
the geometry itself requires in a general computation and how their
work relates to the scale of the input. The [paper's sectoral question](../../papers/determining-algorithmic-complexity/tex/main.tex#L369)
also needs a justified scale for each family and a comparison across
all admitted diagrams. Neither geometric face has been identified
with a complexity class.

## When can a verifier give back a witness?

The [paper's verifier](../../papers/determining-algorithmic-complexity/tex/main.tex#L291)
receives a candidate. How much of the input has to survive the
crossing if we have to prepare the record **before** seeing that
candidate?

[The theorem](BranchFiberReturn.lean) takes $d=2^n$ parents over a
live base $R$. An input $F$ gives definite answers there. Vary the
candidate level independently, with $m=2^a$ candidates over any live
base $S$. Consider a relation $V(F,A)$ between input and candidate.
The original exclusions are one example. No condition on $V$ enters
the datum.

[Here is what a verifier on a computed record forces](BranchFiberVerify.lean).
On the eligible level, each answer is definite and independent of
candidate names. Inputs agreeing on every parent give the same
answers. Moreover two inputs yielding the same record have to agree
on every candidate. These conditions also suffice for a verifier on
that record. The proof uses a compatible input to describe the answer
and proves every compatible input agrees. [Restricting to eligible
candidates](BranchFiberRestrict.lean) leaves other values of the
relation unconstrained.

### One record or one check at a time?

Fix a total allowance $k$ for combinations and questions and an
allowance $h$ for questions. Use the flexible paths above, including
reuse, early stopping and extra supplied tables.

| Requirement | Quantifiers at these allowances |
| --- | --- |
| Supplied checks | For each supplied $A$ some path gives its answer. |
| Common verifier record | One path gives a record supporting a single verifier for every later $A$. |
| Witness | One path returns an eligible candidate, accepted whenever any candidate is accepted. |

**A common verifier record gives a witness at the same two
allowances.** Select from the accepted candidates using
[one rule on the candidate level](BranchUniformChoice.lean).
Agreement of records forces the same set, hence agreement of the
choices. The [decoder](BranchFiberDecode.lean) handles every
representative. The [path transformation](BranchFiberTransfer.lean)
changes what constant leaves return. It reuses their preceding
questions and combinations. When no candidate succeeds, the returned
candidate only has to be eligible.

**Supplied checks alone do not imply this.** For the simultaneous
exclusions the [actual candidate paths](BranchFiberRates.lean)
have sharp counts.

| Return | Total | Questions |
| --- | ---: | ---: |
| Check a supplied child | $1$ | $1$ |
| Return a child | $d-1$ | $n$ |
| Preserve the ability to check any later child | $d$ | $d$ |

At every prescribed answer count $h$, take $n=h+1$. Each supplied
check still takes one question. No path with $h$ questions returns a
witness, regardless of the total allowance. A path with $h+1$
questions does so. The [uniform supplied check](BranchUniformCheck.lean)
uses the same pair of tables across candidates and levels here. In
general, the supplied-check condition permits a different path for
each candidate.

### The common witness test

Consider the inputs giving a particular signal, up to table agreement.
Call this set its fiber. Ignore failing inputs in the fiber when
intersecting the sets of successful candidates. If there are no
successful inputs, every eligible candidate is allowed.

[One decoder exists](BranchFiberIndexed.lean) exactly when each
realized fiber has a common allowed candidate. This applies to a
relation with definite, representative-independent answers on the
levels above and a signal invariant under agreement on all parents,
with a definite signal comparison. That comparison follows on any
indexed carrier. To prove sufficiency, [test for a conflicting
input](BranchFiberMember.lean) in the finite archive. This makes
membership in the intersection definite. The [selection rule](BranchFiberCommon.lean)
then works on all these intersections without a premise of choice.

At fixed $k,h$ the [path criterion](BranchFiberPath.lean) is stronger.
A witness path exists exactly when some path at these allowances
returns a signal with a common candidate in each fiber. There is no
additional comparison premise on that signal. [Record its answers](BranchFiberTrace.lean)
on the level with $2^h$ places. Every new fiber lies inside an old one.
The record is computed at the original allowances and its agreement
is testable. The new leaf values can depend on the answers leading to
the leaf. [Protecting the record](BranchFiberProtect.lean) before
pairing preserves the criterion. The [same two-allowance result](BranchFiberExact.lean)
holds for an arbitrary requested output as well. This concerns the
final return. The work of forming intermediate tables remains a
separate question.

### Where does the opposite matter?

Suppose the signal before pairing lies on a doubled level and already
supports every candidate check. [Pairing merges exactly agreement
and opposition](BranchFiberCompare.lean). The [two return tests](BranchFiberCross.lean)
now simplify.

* Every check survives exactly when opposite signals give identical
  sets of acceptable candidates.
* A witness survives exactly when successful inputs with opposite
  signals have a candidate in common.

The second test uses the original verification property. In general,
pairwise intersection is too weak. [Exclude each of the $d$ parents
in turn](BranchOverlapExample.lean), with $d>2$. Every pair admits
a common parent, yet no parent works for all of them. Omitting one
restriction leaves just the parent it excluded, up to agreement.

[One actual collision](BranchFiberCollision.lean) illustrates the
difference. A full record takes both the unit and its opposite as
values. They have the same paired reading. Requiring the record
itself as the unique candidate prevents witness recovery after
pairing. Also allowing the unit makes a common witness possible.
Checking the opposite still distinguishes the two inputs.

### What scale has been recovered?

For these finite inputs, [one complete path](BranchFiberUniversal.lean)
with $d$ questions and $d$ total steps supplies a record for every
relation satisfying the answer conditions, regardless of candidate
depth. It can give a witness for each such relation.
[Requiring the full record as the candidate](BranchFiberSharp.lean)
forces both counts to be at least $d$. These upper bounds are sharp
across the relations. Leaf values may differ between relations.

The theorem counts path occurrences. It does not bound the work of
specifying a relation, filling the leaves, evaluating an arbitrary
reading, or realizing a bridge. It leaves open whether the datum
forces a low-cost common record, or a cheaper path with common
witnesses, from a low-cost supplied verifier in the
[paper's sense](../../papers/determining-algorithmic-complexity/tex/main.tex#L369).
The answer counts alone do not settle the cost of resolving those answers. See the [change counts](BranchFootTasks.lean) for the comparison on original contacts.

## Can the return dispense with a record of the route?

Yes, for some tasks. Suppose the return has no access to the original
input after arriving at a shared state. Every successful input reaching
that state must admit the same answer. A witness need only be one
candidate that works for them all. If the return can consult the input
again, that later question can separate them. The [fiber
test](BranchFiberIndexed.lean) applies to the information actually
available at the final choice.

### Count the possible final answers first

Take any set of eligible candidates. Require that every successful
input accepts at least one member. The set need not specify which one.
It may be empty if no input succeeds. Even then the path must return
an eligible default. Write $\mathcal H(b)$ for the
existence of such a set with at most $b$ members up to table
agreement. This is `hitsWithin` in the [joint theorem](BranchSlotReturn.lean).
There is no path, transcript, or input-to-candidate assignment in
this test. The count uses the recovered row intervals.

| Task on $d=2^n$ parents | Least number of final alternatives | Reason |
| --- | ---: | --- |
| [Return a child under the exclusions](BranchSlotMinimum.lean) | $d$ | Each parent can be the sole positive one. The square of the answer must be that parent. One lift per parent suffices. |
| [Return the value of the full input archive](BranchSlotPinned.lean) | $2^d$ | Every archive value occurs and is required up to agreement. |

Neither argument counts steps. With eight parents, the first task
needs eight possible final answers. **Three** is the minimum number
of binary questions in the path model below. It follows by comparing
eight with the number of possible answer sequences. It does not count
three required geometric round trips or assign an entropy to one.

### When do the alternatives suffice?

Let $h$ be the number of binary questions allowed, $b=2^h$, and
$k$ the allowance for questions and joins together. The [exact
criterion](BranchSlotExact.lean) applies to every relation that
satisfies the [answer conditions](BranchFiberVerify.lean), at any of
the recovered candidate depths.

* $\mathcal H(b)$ holds exactly when a witness path exists for some
  $k$ with at most $h$ questions. In this case $k=d-1+h$ suffices.
* If each supplied check fits one step and one question, the same
  test is equivalent to having a path with $k=b-1$ and $h$ questions.
  This is an upper bound on total steps, without a claim of minimality
  for an arbitrary relation.
* With [zero questions or zero total steps](BranchSlotZero.lean), one
  eligible candidate has to serve every success. Every supplied
  check at such a bound is constant on the inputs.

For necessity, [label the possible histories](BranchSlotNecessary.lean)
of a successful construction. [Fill unused positions](BranchSlotFill.lean)
with a fixed eligible candidate. [Merge repeats](BranchSlotImage.lean)
when counting the final values. Conversely an [indexed set](BranchSlotList.lean)
can occupy the $b$ places, with unused positions filled even when
the set is empty. [Choose a passing place](BranchSlotChoose.lean)
and [realize that choice](BranchSlotDepth.lean) with the stated
allowances. The argument uses finite selection, including the case
of inputs with no witness.

For one-step checks there is also a [direct construction](BranchSlotDirect.lean).
Each check is [controlled by one parent](BranchSlotSingle.lean).
In the existing walk of the $b$ places, substitute the corresponding
candidate test for each parent answer. [Pulling back the path](BranchSlotPull.lean)
accounts for the local context of every later question. [Return the
listed candidate at each leaf](BranchSlotApply.lean). The walk keeps track of which parents it inspects. It can use earlier
answers to determine later questions. This construction bypasses the
general archive and history encoding. It still uses a fixed assignment
of candidates to places. No table of the route taken on this input
has to be returned. No bound on the physical
storage of an implementation follows.

### Exactly when does each supplied check suffice at the same question bound?

Fix the input depth and vary the candidate depth and relation. When
total steps can vary, `matchesQuestions` asks whether the existence
of supplied checks with $h$ questions implies a witness path with
$h$ questions for every such relation. One total bound must work for
all supplied candidates. The witness path may have a different total. `matchesAt` fixes the same
total allowance $k$ for both sides as well.

| Question allowance | Implication for varying totals, and for each fixed $k\ge d$ |
| --- | --- |
| $h=0$ | Holds by a single fixed choice. |
| $0<h<d$ | Fails for the relation requiring the full archive value. |
| $h\ge d$ | Holds by reading every parent and selecting a witness. |

The [threshold proof](BranchSlotThreshold.lean) allows unused
steps. [Checking a supplied candidate](BranchSlotSupplied.lean)
takes at most $d-1$ joins followed by one question, even for the
archive relation. Returning its value can require all $d$ questions.
This example explicitly asks for that value. The exclusion example
shows how much cheaper an answer can be when the task allows the
return to discard information.

The comparison quantifies over supplied candidates before choosing
a checking path. It does not require a single path taking the candidate
as another input. Charging the joins matters. A one-question check
may depend on every parent. The [paper](../../papers/determining-algorithmic-complexity/tex/main.tex#L247)
also counts work on the paths and at their interfaces. Which costs
are forced for every admissible realization, and which scale the
datum selects for a family, remain open. The threshold is a decision
about these path allowances only.

## What does the shortcut itself have to preserve?

Keep the same paired return and change only which answers the task
accepts. [Pairing a complete reading of the input](BranchSpanLoss.lean)
merges two values. If the task requires the original value back, the
pair alone fails. **One extra binary distinction suffices.** If the
unit is also accepted on every input, the same pair needs **no extra
distinction**. The proof gives both tasks at every recovered input
depth.

The [repair](BranchSpanRepair.lean) has a stronger property. For any
visible reading at a doubled level, the extra reading can be fixed
before the task is specified. Here visibility means that agreeing
input marks give agreeing tables. The pair together with the last
orientation distinguishes exactly the original values. The same repair therefore
works for every task the original reading could serve. A reading whose
range already avoids collisions needs no repair.

### A minimum without a history of the route

Call an input successful if it has at least one eligible answer.
A reading suffices precisely when every group of inputs it merges
admits one eligible answer common to **all successes in the group**.
It need not distinguish a failure from a success or reproduce every
check. Even a group with no success gets an eligible default. The
[decoder](BranchFiberIndexed.lean) shows why this condition permits
an actual choice. The answer need not include a copy of the path,
an inverse on inputs or a description of the map.

Consider any relation that respects agreement and has definite
answers on the two eligible levels. Write $l$ for the least size
of a set of eligible candidates meeting every successful input,
counting distinct tables up to agreement. The [minimum](BranchSpanMinimum.lean)
is attained. Its [binary depth](BranchSpanDepth.lean) is the least
$r$ with $2^r\ge l$. Both are unique up to row agreement. If there
are no successful inputs, $l=0$. If a single candidate serves every
success and there is a success, $l=1$. Both give $r=0$. A level of
depth zero has one place.

The proof [counts subsets](BranchSpanSubset.lean) and
[decides the covering test](BranchSpanDecision.lean) using recovered
finite comparison. It then [passes in both directions](BranchSpanCapacity.lean)
between a covering set and a reading of the input. The
[general result](BranchSpanValue.lean) gives $l\le m$ and $l\le 2^d$,
where $m=2^a$ is the candidate count and $d=2^n$ the parent count.
In particular $r\le a$ and $r\le d$. This proof never has to count
the histories leading to a reading.

### Does a second reading help?

The comparison uses readings that agree whenever the original input
marks agree. Depth $i$ means a recovered level with $2^i$ places.
The [interface laws](BranchSpanInterfaces.lean) specify exactly what
is available at the final choice.

| Information available | Necessary and sufficient condition |
| --- | --- |
| One freely chosen reading of depth $i$ | $i\ge r$ |
| Only the second of two readings of depths $i,j$, where the first determines the second | $i\ge r$ and $j\ge r$ |
| Both freely chosen readings, each allowed to consult the original input | $i+j\ge r$ |
| A prescribed first reading and a further reading of depth $j$ allowed to consult the input | Within **each** value of the first reading, at most $2^j$ candidates suffice to meet all successes there. |

For [successive readings](BranchSpanSerial.lean), a distinction
lost by the first cannot be recovered by the second alone. For
[joint readings](BranchSpanParallel.lean), the two levels together
correspond to one level of the summed depth. This follows by
[splitting off the last orientation](BranchSpanTag.lean) and
[recombining the levels](BranchSpanProduct.lean) in both directions.
Two particular readings may still duplicate one another. For a
[fixed first reading](BranchSpanConditional.lean), different
values may call for different lists of candidates. The proof
[chooses the lists together](BranchSpanRows.lean) and
[assembles one second reading](BranchSpanPatch.lean).

For the [exclusion task](BranchSpanChoice.lean) on eight parents,
$l=8$ and $r=3$. Depths one and two **can** suffice together,
because two places paired with four supply eight possibilities.
Those depths fail in succession when only the second survives.
Three measures binary depth here. No conclusion requires three
geometric crossings or a unit charge for a crossing.

### Can a shortest sufficient reading survive a shortcut?

Start with any visible reading that suffices for a witness and
has the least binary depth $r$. [The paired return](BranchPrefixPair.lean)
has an exact test.

* At depth zero it still suffices by itself.
* At every positive depth, **pairing that reading alone cannot
  suffice**. One extra binary distinction is necessary. The last
  orientation bit supplies it.

At positive depth, if a common answer survived, the square of the
original value would already suffice. This square merges exactly
the same inputs as the pair and belongs to the preceding level.
That contradicts minimality. The repair supplies the converse.
This argument concerns a reading already at its minimum. The
earlier example allowing the unit begins with a redundant reading.

Now write $r=i+j$. Project each reading back to its ancestor at
depth $i$. The [geometric product](BranchSpanProduct.lean) gives
that ancestor by successive squaring. It also recovers a second
value on the level of depth $j$. The ancestor is unique up to
agreement regardless of how the second value is named. The
[two projections together](BranchPrefixComplete.lean) still serve
every task the original reading served.

For **each** such minimum reading, [the least additional depth after
this projection](BranchPrefixCuts.lean) is exactly $j$. A new reading
can consult the whole input again and need only allow an acceptable
candidate. If one of depth $k<j$ worked, the two readings together
would suffice at $i+k<i+j$. Conversely the recovered second value
suffices, and [recoding it](BranchPrefixLoss.lean) allows every
larger depth.

For the eight-parent exclusion example a depth-three reading can
be reduced to its depth-one ancestor. Another reading with four
places suffices. Two places cannot suffice even if the original
input is available to that reading. This is a statement about
distinctions available together. It imposes no physical record
of the route, cost per step or minimum number of traversals.

### What if a candidate has already been supplied?

Fix one relation at one pair of levels. [One reading of the input
and the supplied candidate](BranchSpanSupplied.lean) can distinguish
exactly the yes and no answers. Zero depth suffices exactly when the
answer is constant over all such pairs. Every positive depth suffices
because the two orientations can name the two results. This measures
the information **after** the test. The construction uses the result
of the test, so it gives no bound on the work to evaluate it.

At fixed $d$, [the implication](BranchSpanTransfer.lean) from such a
reading at depth $h$ to an input-only witness reading at that depth
holds for every eligible relation and candidate level exactly when
$h=0$ or $h\ge d$. At zero the premise forces constancy. In between,
[the archive](BranchSpanArchive.lean) requires $2^d$ different final
values. At and above $d$ all input patterns fit. The
[combined theorem](BranchSpanReturn.lean) constructs these levels
and examples from the same marked solution.

This comparison has no choice of elementary paths or unit costs.
It measures which distinctions must be available to return an answer.
The [paper](../../papers/determining-algorithmic-complexity/tex/main.tex#L247)
also asks about the work to form and transfer readings and the
scale across an entire family. An information bound alone does
not settle those questions.

## How much remains to be distinguished along a route?

Fix a task $V$ and an initial reading $Y$. Suppose $Y$ lies on a
recovered finite level and agrees whenever the input marks agree.
Define $j(Y,V)$ to be the least depth of a further reading that can
complete the task with $Y$. The new reading may consult the original
input. [Existence and attainment](BranchResidualValue.lean) hold for
every eligible task and every such $Y$. [Uniqueness](BranchResidualOutcome.lean)
is up to row agreement. A depth of zero means precisely that $Y$
already admits a common answer for each group of inputs.

To see where the minimum comes from, [test each possible first
value](BranchResidualTest.lean). Its successful inputs must be
covered by at most as many candidates as there are places in
the supplementary reading. Each test is definite on the recovered
level. The selector detects any failing value. The first count
where all tests pass gives [the minimum depth](BranchResidualMinimum.lean).
No enumeration of all ways to move between readings enters the proof.

With the [constant unit reading](BranchResidualStart.lean),
$j(Y,V)$ is exactly the original task depth $r$. Giving a first
reading can only lower this requirement or leave it unchanged.

### Comparing readings by what can be done afterwards

Suppose the next reading is $Z$. An allowance $i$ works for this
change on task $V$ if every way of finishing from $Z$ with $k$
further binary distinctions implies that finishing from $Y$ is
possible with $i+k$. The proof compares existence at every depth.
It does not translate an implementation or require the same choices.

Now suppose $Z$ is visible and fits a recovered finite level.
What if the allowance must work for **every** subsequent task?
[One task tests the entire comparison](BranchResidualReplace.lean).
Ask for $Z$ itself, up to agreement. It can be obtained from $Z$
with zero extra depth. Conversely, if $Y$ and a depth-$i$ supplement
recover $Z$, [combine the supplement](BranchResidualCompose.lean)
with any depth-$k$ completion from $Z$. Agreement on this pair and
$Y$ forces agreement on $Z$ and hence a common answer for the task.
Only the proof needs the intermediate comparison. The returned
candidate need not encode the route.

### Can a chain of changes lower the total?

The two tests for one change can differ. The first concerns a fixed
task. The second protects all later uses of the next reading. For
each test, take the closure of single changes under concatenation,
adding their depth allowances. The sum is the depth of the recovered
product of full levels. The [composition proof](BranchResidualTrans.lean)
transfers every possible final allowance across two changes. This
gives the [same comparison at the total depth](BranchResidualChain.lean)
for a chain of any finite length. This argument requires no
visibility or finite level for intermediate readings.

Require the last reading to be visible on a recovered level and to
supply a common answer. The [exact result](BranchResidualRoutes.lean)
is that **both kinds of route exist at total allowance $i$ precisely
when $i\ge j(Y,V)$**. One direction finishes at zero further depth.
For the other, [pack the original reading and a sufficient supplement](BranchResidualPack.lean).
The packed reading is an eligible endpoint and the supplement
suffices even for the stronger comparison. The endpoint is free to
vary. The two comparisons need not coincide at a prescribed endpoint.

For example, the archive task on eight parents needs eight binary
distinctions from a constant start. Returning an allowed child
under the exclusions needs three. A route for that second task
can omit what would be needed to identify the full archive.
Preserving every later use of an archive as a required endpoint
would force recovery of the archive itself. Comparing only the
ability to finish the exclusion task imposes no such requirement.

### What can the pair cost in additional depth?

Start with any visible reading $Y$ on a doubled level. Its paired
return and its square merge the same inputs, so [they admit the same
supplements](BranchResidualPair.lean). Write $j'$ for the least depth
needed after pairing. Then [exactly two possibilities](BranchResidualStep.lean)
remain, $j'=j(Y,V)$ or $j'=j(Y,V)+1$. The lower bound follows because
$Y$ determines the square. The upper bound uses the one orientation
bit that suffices to recover every distinction of $Y$. The proof
requires no assumption that $Y$ already gives a witness. The earlier
minimum-depth example forces an increase from zero to one. Allowing
the unit as an answer leaves zero unchanged.

### What is the worst task after the first reading?

Let $M$ range over its entire level and agree exactly when the
input patterns agree. Write $j_M$ for the least
depth needed after $Y$ to recover $M$. At extra depth $i$, compare
the ability to communicate an already evaluated check on an input
and supplied candidate with the ability to give a witness using
$Y$ and a supplement of depth $i$. [The implication for every
eligible task](BranchResidualAll.lean) holds exactly when $i=0$
or $i\ge j_M$. At zero the premise that a supplied answer fits forces constancy
over all eligible input and candidate pairs.
At positive depth the archive itself tests necessity. Its recovery
suffices for every eligible relation. The [combined theorem](BranchResidualReturn.lean)
supplies the archive and these thresholds for each parent level.

This analysis measures the remaining information at an interface.
It allows the original input to be consulted and charges no extra
work for evaluating a predicate or choosing a reading. It does not
establish how to realize each comparison by an admissible diagram
at the same expense. In particular, the sum used for this closure
has not been identified with the paper's total path and interface
entropy, and no scale for a family has been assumed.

## Can we use a shortcut without keeping the map?

Yes, if the two values that come back suffice for the task. Fix a
visible first reading $Y$ and a visible second reading $W$ at finite
levels. Group the inputs that give the same pair of values. Within
each group, ask for **one eligible answer accepted by every input
that has any accepted answer**. Inputs without a solution impose
only eligibility.

[The direct test](BranchExecuteDirect.lean) proves both directions.
A common answer in each group gives a single rule on pairs of
values. Use it to label the final branches. Conversely, a rule on
those values must give equivalent answers throughout each group.
For example, if two inputs return the same values and require
different unique answers, no such rule works. If they allow a
common answer, there is no need to distinguish them for this task,
even if a later task would.

This result concerns the **given** two readings. Neither the proof
of this test nor its use to [compose paths](BranchExecuteGraft.lean)
requires a history of the questions. The construction supplies the
rule. It need not output that rule, reconstruct the input or record
a map of the route. This differs from preserving a particular
reading for every future use.

### Is the minimum attained by a path?

Take $d=2^n$ and write $p+1=d$. Fix a first reading of depth $i$.
Let $j$ denote the least remaining depth from the preceding section.
For each proposed additional depth $h$, [four tests](BranchExecuteExact.lean)
all give the same answer, namely $j\le h$.

* One supplementary path works together with $Y$, with any finite
  total allowance sufficient for that path.
* One such path works with total allowance $h+p$.
* At those allowances the supplement can also make a protected
  paired return, use the same answer rule and combine with any
  path giving $Y$.
* For every first value separately there is a path with allowances
  $h+p$ and $h$ solving the task restricted to that value.

The first test quantifies over **one** path for all first values.
It can read the input again. The last test permits a different
path for each value. Their agreement comes from the common
answer test, the product of levels and the recovered selector.
The proof does not choose from an arbitrary family of paths.

For necessity, the [branch trace](BranchExecuteTrace.lean) of an
arbitrary path fits the level at depth $h$. It need only determine
the supplementary output. For sufficiency, [realize the reading](BranchExecuteLevel.lean)
with one preparation of the input parents. The trace is used in
the proof of the lower bound. It is absent from the fixed reading
test above.

### Accounting for the first reading

[The final construction](BranchExecuteReturn.lean) gives a path
for the first reading as well. There are two ways to account for it.

* [Keep a given first path](BranchExecuteCombine.lean). Add the two
  total allowances and the two question allowances. This also works
  through the [protected return](BranchExecuteNormal.lean).
* [Read the pair together](BranchExecuteJoint.lean). At the least
  additional depth, the question allowance is $i+j$ and the total
  allowance is $i+j+p$. One preparation suffices. The joint reading
  determines both components and its final labels can give the answer.

The original minimum $r$ satisfies $j\le r\le i+j$. The total
allowances are upper bounds. A constant first value or a redundant
distinction need not consume its full allowance. The path rules
charge joins and questions. They allow changing the final labels
without a further question or join. They impose no separate bound
on the description of those labels. A count of crossings in a
particular route has yet to be shown intrinsic. The comparison here
does not determine the rate for all families in the paper.

## Which rates let checking and finding agree across families?

There is an [exact answer for the two path counts](BranchRateReturn.lean).
Write $d=2^n$ for the number of parents. An allowance gives a total
number of joins and questions, and a bound on questions alone. A
schedule may offer several pairs at a depth. The family must use
one schedule across **all** depths, including every admitted candidate
depth, input table, candidate table and task in the family.

Start with any collection of schedules. Include the unit pair at
every level and allow finite sums of schedules, adding both counts
at the same level. The sum is formed once for the whole family.
Choosing a different number of summands separately at each depth
would change this comparison.

**Construction and supplied checking cover the same families exactly
when one such schedule has room for $d$ total steps and $d$ questions
at every depth.** The two bounds must hold for the same offered pair
at a given depth. When this happens, that schedule actually suffices
for both operations on every legal task. The proof of [equality](BranchRateEquality.lean)
includes the reverse implication from construction to checking.
Constructing a single acceptable answer does not by itself explain
how to check a different candidate.

### Why are one-step checks enough to start the comparison?

Take any positive input depth and allow any candidate depth.
Suppose every supplied candidate can be checked in one step with
one question. A check can then depend on only one parent. This
parent can depend on the candidate. [One rule across all depths](BranchRateSelector.lean)
now chooses among the eligible candidates. It uses a fixed rule for
the two children. The proof shows that every iteration of that rule
at the same depth agrees on the selected table. No list of selectors
is supplied.

For each parent $A$, ask whether one candidate works whenever $A$
is marked, and whether one works whenever it is unmarked. For the
first side, [test two inputs](BranchRateCorners.lean) with all parents
marked and with only $A$ marked. Any other parent takes both values
in those tests. A check controlled by that other parent must
therefore pass for either value. The complementary tests handle
the second side.

* If some parent has a candidate on each side, [one question](BranchRateTwo.lean)
  selects the answer.
* Otherwise, [select one candidate per parent](BranchRateCover.lean).
  A passing candidate is controlled by some parent. Its side at this
  input has an answer, so any available choice at that parent must
  be on that same side. This proves coverage of every success.

The [parent walk](BranchRateUpper.lean) now suffices with $d-1$
total steps and $n$ questions. The [exclusion task](BranchRateSharp.lean)
forces both bounds simultaneously. At depth zero the single parent
can still carry a mark. Checking a proposed complete pattern there
takes just the unit pair and returning it forces the same pair.

### Why is the full pattern necessary?

[Testing every family](BranchRateFamilies.lean) includes the family
of **all** tasks whose checks fit a given schedule. If checking
always transfers to construction, two applications suffice.

1. Start with unit checks. The exclusions force the first resulting
   schedule to admit $(d-1,n)$ at every positive depth.
2. Choose one of the two children of each earlier parent. There are
   $d/2$ of these children. Ask for their entire pattern of marks.
   Each proposed pattern can be checked with $d/2$ total steps and
   one question, so it fits the first resulting schedule. The
   [same two counts transfer back](BranchRateSection.lean) from any
   solution on the larger input to a solution on the earlier level.
   The latter needs at least $d/2$ of **each** count. This constrains
   the second resulting schedule at every positive depth.

Adding that second schedule to itself gives room for $(d,d)$
at every depth. The [initial level](BranchRateNext.lean) is handled
separately. For instance with eight parents the two checks need at
most $(1,1)$ and $(4,1)$. Construction for the first family forces
$(7,3)$, enough to admit the second check. Construction for the
second family forces $(4,4)$. Two copies of the latter allowance
cover $(8,8)$. This is a comparison of available bounds, with no
requirement to traverse either route twice.

Conversely a complete record at $(d,d)$ supports every candidate
test and [allows an answer](BranchRateFull.lean). An input without
a solution requires only an eligible output.

### What is still free?

The equality test has opposite answers for two internally exhibited
collections. Starting with the unit alone gives [only fixed bounds](BranchRateFixed.lean).
For any such bound the exclusions at the next depth refute transfer.
Including the complete pattern schedule gives equality. These are
two measurements on the same datum. Neither example establishes
which measurement the datum selects as low cost.

The paper's [family comparison](../../papers/determining-algorithmic-complexity/tex/main.tex#L368)
motivates this test. The proof uses the counts of the existing path
rules. Each supplied candidate may have its own checking path. One
schedule must serve the whole family, while the actual paths may
vary by task. The depth-indexed selector is uniform, but no bound
on producing arbitrary path descriptions follows. The proof leaves
open the cost of evaluating the supplied information, the selection
of admissible diagrams and the relation of these counts to the
paper's edge and interface entropy. It does not identify a face
with either class.

## Which branch has to survive a shortcut?

At depth $n$ there are $d=2^n$ parents. Take $n=3$, giving eight
parents. Each carries an independent mark.
If the problem is to return a child of any marked parent when one
exists, [eight possible sole survivors](BranchSpanChoice.lean) force
eight distinguishable answers. Three binary answers suffice to name
one of them. The [path bound](BranchFreshReturn.lean) also counts joins.
It gives seven total steps and three questions in the worst case.
These counts say nothing about a minimum number of geometric crossings.

| What must the return do? | Total steps | Binary questions |
| --- | ---: | ---: |
| Check a supplied child in this example | 1 required and attained | 1 required and attained |
| Decide if any child passes | 8 required and attained | 1 required and attained |
| Return an eligible child if possible | 7 required and attained | 3 required and attained |
| Answer a question about any parent picked afterward | 8 required and attained | 8 required and attained |

For the witness row, group the inputs by the two readings that
come back. A [direct rule](BranchExecuteDirect.lean) can use those
readings without a record of the route exactly when, in each group,
one candidate works on every input that has a solution.

For the last row, **one path** has to return before the parent is specified.
If any mark can then be requested, inputs disagreeing on it must have
different returns. Conversely, distinguishing all such inputs suffices
to answer each later question. This [equivalence](BranchScaleLater.lean)
also characterizes when checking and finding cover the same families
for a collection of schedules. It requires the ability to recover
the marks, with no requirement to store the crossing map or its history.

### When only existence matters

[Ask whether any candidate passes](BranchScaleDecision.lean).
For every starting collection of schedules, the implication from
supplied checking to deciding existence holds across all families
exactly when one generated schedule can offer **$d$ total steps and
one question** at every depth. The same offered pair must meet both
bounds. The [exclusion family alone](BranchScaleNeed.lean) forces them.

For the reverse implication, [use the first mark](BranchScaleReading.lean)
and join one further mark at a time. The last question is definite
by the earlier selection theorem on the candidate level. The path
may use a large intermediate table, but only the resulting bit has to
come back. The path rules count one probe even if evaluating its
predicate requires substantial internal work.

Allow the pair $(d,1)$ at every depth and any fixed finite sums of
these pairs and the unit. Then existence can be decided for every
legal task. Each fixed sum still has a constant question bound,
so the [family implication for witnesses](BranchScaleDecision.lean)
fails. Also, no such schedule can answer an arbitrary parent
question posed only after the return at every depth.
This separates the two requirements even when total capacity is ample.

### One measurement applied to two different objects

For a family of distinguishable values, ask which binary levels can
name every value while preserving and reflecting agreement. The
[least such depth](BranchScaleUnique.lean) is unique up to row
agreement. At depth $n$ put $d=2^n$.

* A [single parent](BranchScaleEncode.lean) has $d$ possible values.
  Its least depth is $n$.
* The [assignment of marks](BranchScaleMarks.lean) has one independent
  choice at each of the $d$ parents. Its least depth is $d$.

The [same split](BranchScaleStep.lean) adds one to the first count
and doubles the second. Both readings use the same unit, incidence
relation and binary levels. The second applies to the entire freely
varying pattern, even if only a few of its entries will be read.

### Can a single rule of growth absorb that difference?

[Compare both sizes](BranchScaleReturn.lean) with exactly the same
operations. Start with the unit and the measured size in both path
coordinates. Allow fixed finite sums, products and smaller allowances.
Addition tests concatenation. Multiplication tests repeated use up
to a given count. These are comparisons of counts. No premise says
an actual path must realize a product or that these are all the costs
available in the geometry.

| Size used to form allowances | Result for the two path counts |
| --- | --- |
| Least depth naming one parent | [The exclusion family](BranchScaleSeparate.lean) passes the supplied checks with the unit pair. Every such schedule fails at some depth for [existence](BranchScaleWidths.lean) and for witness production. |
| Least depth retaining the whole pattern | [The base measurement](BranchScaleWhole.lean) already has room for the entire pattern. The full pattern suffices for existence, checking and witness production across every legal family. |

To see why the first conclusion holds for every fixed expression,
test it on the depths $T(i)=2^{2^i}$. One step takes $T(i)$ to
its square, which also covers its double. Each expression therefore
has a [fixed offset](BranchScaleBound.lean) $r$ such that both
allowances at depth $T(i)$ fit in $T(i+r)$. Smaller schedules still
fit. At $i=r+3$, the next index $i+r+1$ equals $2(i-1)$, strictly
below $2^i$. Thus both $T(i+r)$ and its successor in this sequence
are strictly below $T(2^i)=2^{T(i)}$. Even after removing one parent,
the [remaining count](BranchScaleGap.lean) exceeds the total allowance.
This is where the exclusion example forces failure. The proof uses
only the recovered sum, product, order and power relations.

These outcomes distinguish a parent address from an entire input.
They do not select a unique measure of computational work. The paths
still allow local readings and do not charge the evaluation of all
maps. They compare supplied tests, existence and witness production. An
independent identification of the intended decision question and its
intrinsic resources remains open.

## What does a split itself force?

Consider the eight parents in the preceding example. One final
question can distinguish whether any parent passes, after seven
joins. How much branching did that description leave inside the
joins? To answer, return to the two alternatives at a single parent.
A primitive path asks only for a mark at one parent, choosing the
next parent from earlier answers. Its height counts the greatest
number of such splits along a path. A constant answer needs none.

[The comparison of routes](BranchHeightNormalize.lean) preserves the
returned table itself. At every count $k$, three conditions on that
table are equivalent.

1. It can be returned within height $k$ using parent questions.
2. It can be returned within height $k$ with questions through the
   paired reading, using the local entry condition on the supplied
   live tables.
3. It can be returned with at most $k$ joins and questions in total
   by a flexible path, allowing any separate question allowance.

In the third case, both allowances can then be taken equal to $k$.
This is an equality of attainable bounds. It leaves the individual
joins free to have different realizations. An expanded tree can
contain many nodes that the input never visits.

### A test that mentions no route

Fix the task. Keep the inputs still possible after the answers so
far. For any such set $C$ with definite membership respecting agreement,
ask whether a height is sufficient on $C$. For a witness, an input
without a solution imposes no success requirement.

* At zero, one eligible candidate must work on **all** successful
  inputs in $C$. If none succeed, every eligible candidate works.
* At $i+1$, there must be **one** parent $A$ for which $i$ suffices
  on each of the two parts of $C$ obtained by fixing the mark at $A$.

The [two equations](BranchHeightLaw.lean) are consequences of the
primitive return paths. Every other test satisfying them gives the
same answer at every recovered count. The proof establishes that
these answers are definite. It does not take a minimum over an
undecided collection of routes.

[The minimum exists](BranchHeightMinimum.lean), is attained by a
paired path and is unique up to agreement of rows. If it is $i+1$,
[every choice of first parent](BranchHeightTask.lean) leaves at least
one part needing $i$ or more. Some parent leaves both parts within
$i$, and at least one of its parts needs exactly $i$. Both parts
have actual minima, including empty parts. This gives an intrinsic
height **within the three equivalent descriptions**.

### What changes when each join is expanded?

[The three least heights](BranchHeightThree.lean) exist for the same
task and the same two levels. The first bounds the checks of all
supplied candidates, allowing the path to depend on the candidate.
The second answers the existence question. The third returns a
witness. A definite answer can be expressed as a choice of one of
the [first two tables](BranchHeightTags.lean) without changing the
[least height](BranchHeightReport.lean).

| Demand in the eight-parent example | Least expanded height |
| --- | ---: |
| Check a supplied child | 1 |
| Decide whether any child passes | 8 |
| Return a passing child if possible | 7 |
| Answer a parent question chosen afterward | 8 |

Thus three remains the sharp number of adaptive questions for the
witness when joins are budgeted separately. Seven is the least
expanded height for the same output requirement. A route need only
produce its answer. The comparison does not require recording the
intermediate maps.

[Across families](BranchHeightReturn.lean), use the total coordinate
of each offered pair as a bound on expanded height. Each offered pair
still has to exist at the depth in question. A separate bound on
questions before expansion no longer restricts the tree. With the
same fixed sums of schedules as before, the following are equivalent.

* Every family checkable at that scale has witnesses at that scale.
* Every family checkable at that scale has existence answers at that scale.
* The checkable and witness-producing families agree.
* One generated schedule has room for the measured width of the
  entire independent input at every depth.

[The exclusion family](BranchHeightRequire.lean) forces the last
condition. Its witness height falls one short of that width. Adding
the available unit once works across every depth. Conversely,
[one schedule](BranchHeightSupply.lean) reaching that width suffices
for all three demands. This explains why the pair $(d,1)$ yields
different conclusions when its second bound is kept and when the
joins are expanded. The theorem proves both conclusions together.

The height equations fix the answer after choosing what a primitive
question reads. They leave open whether every admissible transition
of the datum has such a local decomposition, how to account for
forming a probe or choosing a parent, and which scale the geometry
selects across families. Those identifications are needed to turn
this criterion into an unconditional answer about sectoral cost.

## Which inputs admit a shortcut through one supplied table?

Consider two ways to ask about the same parents at depth $n$.
One way lets their marks vary independently. The other presents
a table $T$ of the form in the original return law, either live
or blank. Mark $A$ when $A$ and $T$ have a common positive entry.
Call this a **contact input**. The comparison is up to agreement of
tables on every entry.

### Which markings does a single query give?

The following four descriptions of a definite, agreement-respecting
marking are [equivalent](BranchSparseLiteral.lean).

1. It is a contact input.
2. It is empty or marks just one parent up to agreement.
3. There is a column $j$ on the original unit axis such that
   $F(A)$ holds exactly when $A(e,j)$ holds.
4. On the children $U$ of these parents it is one query
   $U\star(S\star U)(i,j)$, in the sense that the query answers
   $F(U\star U)$. The probe $S$ must have the same views as $Q$.
   For a given marking we ask for some $S,i,j$ that work
   simultaneously on all children. Already $S=Q$,
   $i=e$ and a column on the unit axis suffice.

The [axis calculation](BranchSparseAxis.lean) uses the adjoint of
the pairing to move a positive contact to the unit axis. The
origin works for the blank table. In the other direction the
[original probe](BranchSparseProbe.lean) fixes its target before
considering the answers. The target either belongs to this level or
does not. In the second case the marking is empty. Both orientations
of a child give the same answer.

### What comes back?

Choose one orientation $L$ of the two children of each parent,
once for all levels. Form the union $W(F)$ of $L(A)$ over marked
parents. Although a union mentions the whole level, the
[formula for any one entry](BranchSparseTarget.lean) uses only
a single mark. Let $T$ be the target of that entry $(i,j)$ at
the unit probe. The entry is present exactly when $T$ is an
eligible child, $L(T^2)$ has that entry and $F(T^2)$ holds.
The controlling parent is fixed before receiving any marks.
None of these entry calculations needs a selector on the markings.

Write $D(W)=C(W\star C(W))$ for crossing through the opposite
and back. The [calculation of the return](BranchSparseRead.lean)
has three cases.

| Marking | Outgoing table $W(F)$ | Returned table $D(W(F))$ |
| --- | --- | --- |
| Empty | Blank | Blank |
| Only $A$ | $L(A)$ | $A$ |
| At least two distinct parents | Outside the supplied form | Blank |

For the third row, a single positive entry of the paired result
would force the marked parents to agree. The blank output of that
calculation cannot be used as a valid passage through the proposed
intermediate table. For the first two rows, no sequence of earlier
positions has to be kept. The returned table supports any later
mark test. To obtain an actual child, take its oriented child when
the table is live and use a fixed default when it is blank.
[One and the same crossing](BranchSparseTogether.lean) gives all
these results on the contact inputs.

### Could a different table do better?

Take any collection of definite markings containing the empty
marking and every singleton. Test a proposed table only on this
collection. At each input and each entry, some parent must determine
the entry on the collection. The parent is allowed to depend on
both the input and the entry. The table must have the supplied
form on the collection. Only the final reading through the opposite
and back is given to the recipient.

The [exact criteria](BranchSparseCriteria.lean) ask for one rule
for the table on the entire collection. For the witness, one
decoder must work throughout. Failure excludes every such proposal.

* A verdict on existence is possible exactly when each marking can
  be expressed by one original unit-axis query. Its column may
  depend on the marking. Agreement of the returns has to determine
  existence, with no bound on the work of decoding it. In this case one
  table can actually answer all the individual checks.
* A child passing the simultaneous prohibitions on every successful
  input can be returned exactly when **one fixed parent** can be
  omitted from the markings so that the remaining inputs each have
  such a query. The rule can return that parent’s child whenever
  nothing else comes back. No failure signal is required.

For example, fix a parent $A$. Permit the empty input, all the
singletons and all pairs containing $A$. Suppress $A$ when making
the outgoing table. If $B$ comes back, its child works. If the
table is blank, the child of $A$ works whenever the input was
successful. This loses the distinction between the empty input and
the singleton $A$. With at least two parents, **no choice** of
entry-controlled supplied table gives a verdict on this domain.
With freely varying marks the [one-table limits](BranchSparseLimits.lean)
are one parent for a verdict and two for a child.

### Where is the branching?

Even on the contact inputs, [reproducing the returned table](BranchSparsePrice.lean)
using questions at individual parents takes at least $d=2^n$
questions in the worst case. Reproducing the parent chosen with
a fixed fallback, before taking its child, takes at least $d-1$. The cheaper requirement of telling
the singletons apart already gives the latter bound. A scan
[attains both discrimination bounds](BranchSparseSharp.lean) for
the corresponding output requirements. Thus for eight parents the
one-table representation coexists with lower bounds of eight and
seven single-parent questions.

These statements compare information requirements. The formula for
a requested cell does not give the whole table at the price of
one question. It gives a potentially different controlling parent
for each requested cell. A marking admitting one query also need
not come with the column of that query. Which of these presentations
is provided by an arbitrary transition, and whether a whole-table
reading is available at the same branching cost as one entry, remain
open. The comparison does not establish a family-wide sectoral
complexity equality or separation.

## Can the last output tell us how many returns occurred?

Suppose there are eight eligible parents and at most one is
marked. Start with the table returned by the paired reading.
It is blank if nothing was marked and agrees with the marked
parent otherwise. What can we learn from it?

| What we ask for | What the same table gives |
| --- | --- |
| Does the unit row have any contact on its axis? | This already detects existence before any further return. |
| Can one **fixed cell** report existence? | Exactly three further uses of the two-sided return suffice and are required in the comparison below. |
| Which parent was marked? | The starting table itself supplies it on success. Once a fixed cell reports existence, even the whole last table loses this distinction. |

Checking a whole row can involve many entries. The first answer
counts no further two-sided returns. It gives no price for checking
the row. The second answer counts repetitions of a particular
operation. The earlier three adaptive questions have a different
meaning.

### Which part of the count belongs to the map?

For a fixed live probe $S$, use the operation in the datum,

$$
B_S(U)=U\star(S\star U).
$$

Start with $U$. Permit any sequence of these operations, even
with different fixed probes. Also allow left products by fixed live
tables anywhere along the way. Count only the occurrences of $B$.
No operation chooses a probe by inspecting the varying input.
[Each such return](BranchRepeatCross.lean) is also $S\star D(U)$
for live and blank inputs, with $D$ the paired reading crossed back.

[All the probe choices](BranchRepeatNormal.lean) leave a single
common factor $K$. After $h$ returns the final table $J(U)$ agrees
with $K\star U^{2^h}$ for every live $U$. Blank stays blank.
Here a power is specified by the same unit action used in the
branch count. At each step the common factor becomes $S\star K^2$
while the power doubles. A left product changes only the factor.

Fix a live $U$ and forget the construction. Consider all live or
blank $V$ for which $J(V)$ agrees with $J(U)$. This set, the fiber at $J(U)$, has
[exactly $2^h$ distinct tables](BranchRepeatIndex.lean).
Consequently, if two constructions yield the same fiber even at
one live input, [their counts agree](BranchRepeatIntrinsic.lean).
The count is intrinsic to the identifications made by this family
of maps. Seeing a single output value alone does not tell us the
fiber of inputs that produced it. Charging for each trip between
geometries would require an additional argument.

### What has to survive?

A question on live inputs can be [read from the final table](BranchRepeatForget.lean)
exactly when its truth agrees for all inputs with the same
$2^h$-th power. No inverse, probe list or record of intermediate
tables is required by the recipient. The proof constructs a
predicate on outputs by asking whether a live input giving that
output satisfies the question. This is a criterion for what the
output determines. It leaves the work of evaluating that predicate
open.

For a concrete reading, take $d=2^n$ parents above $R$ and
use the same contact inputs as before. Write $A_F$ for the union
of the marked parents. It [agrees with the earlier return](BranchRepeatRaw.lean)
for every initial orientation. A [unit-row contact](BranchRepeatRow.lean)
on $A_F$ detects a mark, and so does a unit-row contact after
any of these returns. For a **fixed** entry, take all probes equal
to $Q$ and repeat $n$ times. [Every output cell](BranchRepeatOutput.lean)
then satisfies

$$
J(A_F)(i,j)\iff (\exists A\text{ marked})\land R(i,j).
$$

Choose one positive unit-axis entry of $R$ before seeing $F$.
This gives the desired cell. The same sequence of returns works for every
base at this depth. The final column may depend on $R$.

[The lower bound](BranchRepeatNecessary.lean) allows any
preparation of one live or blank table satisfying the preceding
one-parent condition on its entries. Each singleton must differ
from the unmarked case. Locality then forces all $d$ singleton
tables to be distinct. One common positive entry puts them
all in a fiber of size $2^h$, forcing $h$ to be at least $n$.
[Reversing the signal](BranchRepeatNegative.lean) so a positive
entry means empty would require at most one parent. This last
restriction concerns actual positive entries. A recipient may
still negate the answer after reading it.

The [sharp criterion](BranchRepeatSharp.lean) holds on every
domain of definite markings containing the empty marking and all
singletons. Some such fixed-cell return exists exactly when every
marking is a contact input. Moreover, [decoding the marked parent](BranchRepeatWitness.lean)
from its whole final table works exactly when there is at most
one eligible parent. The [combined theorem](BranchRepeatReturn.lean)
compares the row, cell and parent on a single construction. The
datum supplies these operations. Whether they exhaust the ways
a general question can be answered remains open.

### Can a different product give a shorter answer?

Yes. For eight parents the preceding test uses three two-sided
returns to put the answer in one fixed cell. Allow the transpose
of the varying table as a factor. On the same contact inputs,
**one product gives the answer**. The distinction matters because
a fixed probe and the transpose of the input vary differently.

Write $A_F$ for the union of the parents marked by $F$. A contact
input has at most one marked parent up to agreement. Either $A_F$
is blank, or it agrees with the marked parent. The two readings

$$
A_F\star A_F^{\mathsf T},\qquad A_F^{\mathsf T}\star A_F
$$

[agree at every cell](BranchTraceSharp.lean). They are blank on
failure. On success both give one [positive table](BranchTraceCommon.lean)
$H$ fixed by the base and depth. Choose a unit-axis entry $(e,j)$
of $H$ once. Reading this entry in either product gives exactly the
existence of a mark. For [base $Q$](BranchTraceUnit.lean), $(e,e)$
works for every depth.

The claim also has a converse. Fix a domain of definite markings
containing the empty marking and all singletons. At each input, each
entry of a supplied live or blank table must be determined there
by one parent's mark. The parent may vary with the entry and input.
Allow two such tables $W_F,Y_F$, prepared independently. Some fixed
entry of their product is positive exactly on success **if and only
if** every input in the domain is a contact input. The proof
[compares each successful input with its singletons](BranchTraceControl.lean).
The two factors [distinguish the singletons](BranchTracePoints.lean),
so two different parents cannot both be marked. A [direct entry](BranchTraceZero.lean)
without a product suffices exactly when there is at most one parent.

### Where did the information about the parent go?

At a positive entry $(i,j)$ of $W_F\star Y_F$, the product means
there is a middle name $x$ satisfying

$$
(\forall k,\ W_F(i,k)\leftrightarrow Q(x,k))\quad\text{and}\quad
Y_F(x,j).
$$

For **any** pair of supplied factors giving the positive existence
test above, [two such names have the same row](BranchTraceMatch.lean)
exactly when the marked parents agree. Each success therefore has
one row class. Across all successes there are [exactly $2^n$
classes](BranchTraceCount.lean). A [single decoder](BranchTraceRecover.lean)
takes any representative of the class to a marked parent.

The recipient of a yes or no needs no stored map. Every successful
product agrees at the chosen cell and therefore agrees everywhere.
Even its [whole final table](BranchTraceLoss.lean) suffices to
recover a marked parent exactly when there is at most one parent.
The middle name is a witness to the product relation. The argument
leaves the work of finding such a name open.

### How much product height does a single decision require?

Count the greatest number of nested products on a path. A supplied
table starts at height zero. Transposition leaves the bound unchanged.
A product adds one to a common bound on the two factors. Allow
padding. [Every finite expression](BranchTraceHeight.lean) formed
this way has a height bound in the recovered counts.

A fixed cell decides existence if any two inputs agreeing at that
cell agree on existence. This permits either sign. On the same
domains as above, the [exact height test](BranchTraceDecision.lean)
for $d=2^n$ parents and allowance $h$ is

$$
\text{a decision exists within }h
\quad\Longleftrightarrow\quad
h\ge n\quad\lor\quad
(h\ge 1\ \land\ \text{every input is a contact input}).
$$

| Inputs with eight possible parents | Least height | Reading |
| --- | ---: | --- |
| Empty and singletons | 1 | A positive entry means a mark exists. |
| Empty, singletons and even one multiple marking | 3 | A positive entry can report emptiness. |
| All definite markings | 3 | Only the emptiness sign works. |

Here is why the short case forces the domain. An initially live
output that changes on every singleton must have [height at least
$n$](BranchTraceEmpty.lean). At each initially live leaf a single
positive entry is controlled by one parent. [Following these
entries](BranchTraceShadow.lean) through products and transposes
covers every parent whose singleton changes the output. Height $h$
allows at most $2^h$ such parents. Hence any shorter decision has
blank output on the empty input. [Definiteness](BranchTraceDefinite.lean)
forces [the positive sign](BranchTraceSign.lean) on success. Being
live on every singleton and blank on the empty input [forces
at most one mark per input](BranchTracePresence.lean), even if the
domain omits every isolated pair. [Height zero](BranchTraceShort.lean)
cannot achieve this when there is more than one parent.

Conversely the [walk on all markings](BranchTraceDual.lean)
builds a product of height $n$ whose unit entry is positive on the
empty marking and negative on success. The same walk also gives
a parent selector using intermediate readings. The proof makes no
claim that this selector reads the final product alone.

For an isolated pair $A,B$, a stronger [obstruction](BranchTraceObstruction.lean)
applies at **every** height. If the two singletons and their pair
give live outputs, the empty input gives a live output too, with

$$
W_{\{A\}}\star W_{\{B\}}=W_{\varnothing}\star W_{\{A,B\}}.
$$

This [identity](BranchTraceTree.lean) would carry a common positive
entry on the three successes to the empty input. Thus on the
[full domain](BranchTraceFull.lean) with more than one parent a
decision has to use the opposite sign.

The [joint theorem](BranchTraceReturn.lean) keeps the same unit and
level in these comparisons. Height measures nesting. One product
already asks for agreement of a whole row. The count gives no price
for obtaining that agreement, for preparing every entry or for
extracting a witness. Extending it to all ways of answering a question
would require a further derivation.

This is the distinction behind the [paper's comparison of checking
and constructing a witness](../../papers/determining-algorithmic-complexity/tex/main.tex#L341).
The same product can determine a yes or no and erase every distinction
between successful inputs. To compare the two tasks across all allowed
routes, we still need to know which other readings can replace whole-row
agreement and what branching those readings require.

## How many questions does a matching row require?

Take a product whose fixed positive entry says that some parent
is marked. There are three ways to ask for one bit of information.

1. Is this parent marked?
2. Is this entry of one incoming table positive?
3. Does this proposed name give the middle row of the product?

Here the second question may use either incoming table. The third
uses the whole row agreement in the product. The proposed name
must be fixed before learning the answer. Asking whether **some**
name works would let the question itself answer the existence test.

These three ways of asking give [exactly the same attainable
outputs at every question bound](BranchInquiryJoint.lean). A new
question can depend on all the earlier answers. On the contact
domain even [changing the two factors and the output cell](BranchInquiryRange.lean)
at every question gives the same possibilities, provided the
product is still a positive existence test on that domain.

### A proposed name can be checked locally

Fix a proposed middle name $x$ for $(W_F\star Y_F)(i,j)$. If
$Y_{\varnothing}(x,j)$ is absent on the empty marking, a match
needs this entry to turn on. Otherwise take a column representative
$k$ for $Y_{\varnothing}(-,j)$. Then $Q(x,k)$ holds, so matching
requires $W_F(i,k)$. This entry must be absent at the empty marking,
since the product would otherwise accept it.

In either case the required entry has a [controlling parent
$A$](BranchInquiryControl.lean) at the empty marking. A match
forces $A$ to be marked. The product on the singleton $A$ gives
an actual middle row. Compare that row with $x$. The result is
[one of two exact answers](BranchInquiryLiteral.lean).

* The proposed name cannot match on any admitted input.
* It matches precisely on the inputs marking $A$.

[Every parent occurs](BranchInquiryRows.lean) by using the match
on its singleton. It can also be tested with [one entry in one of
the factors](BranchInquiryCells.lean). Neither argument constructs
a list of all matches before the first question.

### What can adaptation save?

Specify any condition on the input and the final table. Require it
to hold for every representative agreeing with the returned table.
There is an [exact test](BranchInquiryExact.lean) for whether $h$
questions suffice.

* Choose a set $H$ of at most $h$ parents, counted up to agreement.
* One fallback table must work on **all** admitted inputs marking
  none of $H$.
* For each member $A$ of $H$ one table must work on all admitted
  inputs marking $A$.

To see necessity, [follow the path taken by the empty marking](BranchInquirySupport.lean).
Collect the parents controlling its questions. Every input missing
them all gives the same answers and therefore the same result.
Every input marking $A$ agrees on the eligible parents with the
singleton $A$. Thus its label is supplied by the path on that
singleton. Conversely, [remove one parent at a time](BranchInquirySupply.lean)
from the indexing of the set. A positive answer supplies its label
and the negative branch continues with the remaining parents.

This explains the sense in which a fixed set suffices. Its members
can be tested in one order, stopping on the first positive. Neither
a history nor a map of the route has to accompany the result.

### Which information must be returned?

Let $d=2^n$. A row can be returned by giving its entries, without
choosing a preferred name for it. For every matching name $x$ the
entries of the returned row must agree with $Q(x,-)$. The following
[minima](BranchInquiryPrices.lean) hold for each of the three ways
of asking questions.

| Required output | Minimum | Eight parents |
| --- | ---: | ---: |
| Matching row whenever one exists | $d-1$ | 7 |
| Matching row, with a blank table on failure | $d$ | 8 |
| Existence alone | $d$ | 8 |

Different singletons have incompatible row answers. One singleton
can share the empty marking's fallback if no answer is required on
failure. Requiring a blank on failure removes that option. Even a
verdict separates every singleton from the empty marking. These
counts allow any final label. They leave open the work of preparing
an individual question or producing its label.

### When does verification supply construction?

Use [the paper's supplied-witness comparison](../../papers/determining-algorithmic-complexity/tex/main.tex#L362)
on the same contact domain. Allow every candidate level, every
base with the original views and every legal acceptance relation.
Each proposed candidate can have its own checking path. Construction
must give an eligible candidate on every input and a passing one
whenever any passes. At the same allowance $h$ the following
statements hold over **all** those tasks.

| Implication | Exactly when | With eight parents and positive $h$ |
| --- | --- | --- |
| Verification implies construction | $h=0$ or $h\ge d-1$ | $h\ge 7$ |
| Verification implies decision | $h=0$ or $h\ge d$ | $h\ge 8$ |
| Construction implies verification of every supplied candidate | $h\ge d$ | $h\ge 8$ |
| Both construction and verification imply one another | $h\ge d$ | $h\ge 8$ |

For the [forward implication](BranchInquiryForward.lean), start
with the empty marking. If a candidate passes there, follow its
own checking path there. Everywhere that misses its controlling
set the same candidate passes. The remaining inputs can use
[one label per tested parent](BranchInquiryDefault.lean). If no
candidate passes on the empty marking, the label for one omitted
parent serves as the fallback. At zero splits every supplied verdict
is already constant. Asking for a [marked parent](BranchInquiryIdentity.lean)
attains the two positive thresholds.

The [reverse implication](BranchInquiryReverse.lean) concerns a
candidate chosen by the questioner. The datum supplies two distinct
candidates at the first split. Let one always pass and let the other
pass only on the empty marking. A constructor can always give the
first, while checking the second distinguishes every singleton from
the empty marking. The difference matters when comparing the
paper's inclusion argument with a test of a supplied witness.

### Does a different comparison survive across all depths?

Use the same collections of schedules and fixed finite sums as in
the earlier height comparison. A single schedule must serve the
whole family. The [three implications](BranchInquiryFamilies.lean)
now have the same threshold. One generated schedule must offer
room for $d$ questions at every depth. For construction, the
one-question mark task forces $d-1$ everywhere, and one addition
of the unit schedule supplies the last place everywhere. For the
other two directions, the two tasks above already force $d$.
Conversely the entire width suffices simultaneously for all three
requests.

The [combined theorem](BranchInquiryReturn.lean) shows this is
also exactly the threshold obtained for individual parent questions
on **independently varying** markings. The two earlier scales still
give opposite outcomes. We have identified a common condition for
these families of readings. It remains to derive which readings
all admissible transitions can use and which growth rule follows
from the datum. In particular this result prices testing a proposed
middle name one at a time. It leaves the intrinsic status of taking
the whole product in a single step open.

### Which input is being measured?

The [records](BranchInquiryRecords.lean) of the contact inputs are
exactly the parent tables and one blank table. Two such inputs have
the same record precisely when they agree on every parent. This
counts the possible inputs before any request has been made.

At depth $n$ there are $d=2^n$ parents. The [least binary
width](BranchInquirySize.lean) that distinguishes the $d+1$ records
is $n+1$, even at depth zero. This width measures naming capacity.
It gives no procedure for learning the name.

Starting with that width and one unit, allow fixed finite sums,
products and smaller bounds. This is the polynomial comparison
used here. [Adding a single place](BranchInquiryPolynomial.lean)
allows every such schedule to be built from the parent width as
well. For [each schedule](BranchInquiryGap.lean) there is a level
where every offered bound falls below $d-1$. Checking a proposed
parent still takes one question. Neither returning a successful
parent when present nor deciding presence fits the offered bounds
using the individual questions. [One family](BranchInquirySeparation.lean)
witnesses both failures across schedules. Its members admit a
one-question check for each proposed candidate.

### What changes if the path can read a product entry?

Hold the contact records, tasks and measurement fixed. Ask one
question about a product by reading a specified entry. Require
both orders of a table and its transpose to give the same answer.
Every entry of either incoming table must still be controlled by
a single parent. The [construction](BranchInquiryFilter.lean)
keeps exactly those marks lying in a specified part of the level.
A common product entry then reports whether that part contains a
mark. Each part used below comes from the recovered two-way split.

With **eight parents**, a single product entry detects the blank
case. Otherwise ask whether the mark lies in the first half. The
answer leaves four possibilities. Repeating the split leaves two
and then one. At a single parent, the same answer works on every
representative of that input. No part of the output needs to
record the intervening names or choices.

| Request for eight parents | Individual parent, factor entry or proposed middle name | Whole product entries sufficient |
|---|---:|---:|
| Check a supplied mark | 1 | 1 |
| Return a mark when one exists | 7 | 3 |
| Decide whether any mark exists | 8 | 1 |
| Identify the input including absence | 8 | 4 |

The last column counts the indicated observations. It does not
charge for preparing a factor, matching a whole row or making a
particular product entry available. [Descent](BranchInquiryDescend.lean)
only needs to succeed on the marked part. [The empty case](BranchInquiryComplete.lean)
extends this to every input. The resulting [common theorem](BranchInquiryChoice.lean)
uses the single schedule $n+1$ for all eligible tasks and all
three requests when product entries can be read. The earlier
separation holds at precisely that same input measurement for
individual questions.

The existence of a path lets a person choose it. For each level
and task the path has to work for all admitted inputs, and its
next question can depend on the previous answers. Choosing a path after learning the unknown mark would already
require the answer. The schedule is uniform across levels. A bound on
the description or preparation of the individual paths has yet
to be derived. These statements leave open which readings a
fundamental branch supplies and how composing readings is charged.

### Do two coordinates force a three-way distinction?

Use contact between distinct rows for this local question. The
[coordinate law](BranchCoordinates.lean) determines a row by its
two readings. At the doubled unit the [construction](BranchInquiryEncounter.lean)
gives three pairwise distinct rows, each in contact with the
other two. In ordinary coordinate notation they have readings

$$
(2,0),\qquad (1/2,1),\qquad (1/2,3/4).
$$

The proof takes the inverse of the doubled unit for the common
first reading of the last two rows. The last transverse reading
is the complement of the contribution from their first readings.
All three pairings have unit value. The [triangle theorem](BranchInquiryTriangle.lean)
holds for every such triple. No binary reading can exchange its
answer on all three contacts. No row can be in contact with all
three, since two distinct rows fix their common contact up to row
agreement. This gives a sharp local limit of three pairwise
touching distinct rows.

The paper’s [atlas](../../papers/determining-algorithmic-complexity/tex/main.tex#L113)
distinguishes the complex two-ball, its boundary and totally real
planes. A map drawn in a real plane raises a different question.
Draw a triangle and join its center to its three corners. The three
inner regions each share an edge with both others and with the
exterior. This gives four pairwise adjacent regions. The triangle theorem rules out
representing those four by distinct rows with every adjacency a
contact. It also leaves open whether three labels suffice globally
for the distinct-row contact relation. The identification of region
adjacency with a relation on the two faces would require a separate
argument.

## Can the original source supply the shortcut?

Yes, for contact inputs. [One chain of returns](BranchSourceReturn.lean)
works for every input, every level and every base. Its only probe
is the original relation $Q$. The recipient asks for one entry
per stage, going backward through the chain. No test prepares a
new table by first determining which parents are marked.

### Start with the table actually supplied

Let $T$ have the same views as $Q$ or be blank. At the recovered
level of $d=2^n$ parents above $R$, mark a parent when it has a
positive entry in common with $T$. [A common entry](BranchSourceRecord.lean)
forces agreement of their entire tables. A live table outside the
level therefore gives the same empty marking as a blank source.

This distinction matters. The earlier union of marked parents
would have replaced every such outside table by a blank table.
Here the construction has to work on **every** original source
with those marks. It begins with the actual table, including a live
outside table.

Write $T_0=T$. The [successor equation](BranchSourceChain.lean)
on every live or blank input is

$$
T_{h+1}=T_h\star(Q\star T_h).
$$

Each equality is entrywise. The proof [identifies the stage](BranchSourceRead.lean)
by its ancestor in the original return law and [checks that
description](BranchSourceNormal.lean) against actual compositions.
The equation holds before any question, witness request or
orientation of the two roots has been chosen.

For any live target $S$ choose one column $z_S$ on the unit axis
with $S(e,z_S)$. The [same column at every depth](BranchSourceAxis.lean)
satisfies

$$
T_h(e,z_S)\quad\Longleftrightarrow\quad
T\text{ belongs to the level of }2^h\text{ parents above }S.
$$

When that level lies inside the original one, this asks whether
its part contains a mark. The [proof](BranchSourcePart.lean)
works for every source representing the marks.

### Eight parents, one chain

Generate $T_1,T_2,T_3$ from $T_0$. All three returns use the same
probe. The columns below may depend on the base and on previous
answers. They never depend on an undisclosed mark.

| Stage read | Target for the unit-row entry | Information obtained |
| --- | --- | --- |
| $T_3$ | The original base | A miss settles absence. A hit leaves eight possible parents. |
| $T_2$ | One of the base's two roots | Which group of four contains the mark |
| $T_1$ | One of the two roots of the chosen group | Which pair contains the mark |
| $T_0$ | One of the two remaining parents | Which parent is marked |

The two sides at each step come from the disjoint halves of the
recovered level. The [descent](BranchSourceDescend.lean) needs only
the guarantee that the current group contains the mark. An
[initial membership test](BranchSourceSupply.lean) handles every
source outside the level.

This gives two different exact counts.

* **One fixed cell for presence.** Allow arbitrary fixed live probes
  and intervening left products. A cell can decide membership on all
  original sources at [exactly $n$ returns](BranchSourceHeight.lean).
  A blank source fixes the [sign](BranchSourceSign.lean). Any
  successful cell has one full level as its positive set. Its size
  must be exactly $2^n$. In the example the count is three.
* **Enough information for all later parent questions.** The minimum
  number of binary answers is [exactly $n+1$](BranchSourceWidth.lean).
  The lower bound allows any definite questions respecting agreement
  on the marks. [Coding the possible paths](BranchSourceCapacity.lean)
  into the recovered levels shows that a shorter path could name too
  few of the $2^n+1$ records. In the example the count is four.

The first statement allows a fixed sequence of live probes. The
earlier one-product test uses the varying transpose and acts on
the prepared union of marks. Applying that test directly to a live
outside source could report liveness even though no parent is
marked. The quantification over representatives is essential.

### Which other observations could help?

Every fixed-probe entry [either never occurs or picks out one
complete level](BranchSourceProbe.lean). If its value is determined
by the marks, that entire level must be contained in the eligible
one. Otherwise an outside source and the blank source would give
different answers. [Every contained part is realized](BranchSourceLift.lean).
Even allowing the probe sequence and the output cell to change
between questions adds no observations at a given count. [The
unit chain realizes them all](BranchSourceEquivalence.lean).

For an arbitrary request on the marks, ask if each set of
indistinguishable inputs has a common acceptable answer up to
table agreement. [This condition is exact](BranchSourceExact.lean).
Any binary path using definite observations of the marks needs
such answers. Whenever they exist, reading the original stages
from $n$ down to zero suffices. The proof requires no label for a
pattern that cannot occur on a single source.

The [family comparison](BranchSourceFamilies.lean) uses one size
schedule for checking a supplied candidate, giving a candidate
that works whenever one exists, and deciding existence. The common
bound $n+1$ is the measured contact width. Along one path, the
columns and the final label may depend on earlier answers. The
recipient needs no record of the route. The construction needs access
to earlier stages. Keeping them or re-creating them raises a further
resource question.

The [paper](../../papers/determining-algorithmic-complexity/tex/main.tex#L233)
also asks about the cost of the edges and their interfaces. These
counts specify the returns in a shared chain and the binary answers
read along a path. They leave open the cost of evaluating a whole
return, retaining a stage, and providing the columns and labels at
all possible nodes. No extra price or free transition is assumed
in the datum. This result concerns markings represented by a
single live or blank table. Independently varying marks and a
comparison over all admissible diagrams remain separate.

## What happens if both children carry the same answer?

Start with the same level of $d=2^n$ parents above a live base $R$.
A marking $F$ can assign a definite answer to each parent, respecting
agreement. Pool the positive cells of the marked parents into $A_F$.
Or first pass every mark to **both** children and pool their cells
into $D_F$. In $D_F$ the mark on $U$ is the mark on $U \star U$.
The [root calculation](BranchPoolChildren.lean) supplies the two
distinct children at every parent and proves that this is exhaustive.

These two tables distinguish [exactly the same inputs](BranchPoolPreserve.lean).
For [each entry in either one](BranchPoolReindex.lean), either the
entry is always absent or it equals one fixed unit-row entry of
the other table on **all** inputs. A parent may be read using
[either child](BranchPoolIndex.lean). This statement gives the
position of a cell independently of the marks. It imposes no
choice of orientation on the input.

### Can products perform this reassignment?

Give a recipient one table. Allow any finite expression using that
table as often as desired, fixed live or blank tables, transpose,
and the original whole-row product. A binary question reads one
cell of the result. After seeing the answer one may choose a
different expression or cell. No additional expression is supplied
with entries prepared from the marks.

[No expression](BranchPoolObstruction.lean) takes $D_F$ to $A_F$
on all contact inputs, even if there is only one possible parent.
Here is the reason. For any raw pool the
[product and transpose laws](BranchPoolNormal.lean) give three
possibilities for an expression.

1. Its value is a fixed live table.
2. It is a union of transformed parents that remain distinct.
   Each of its cells is a fixed cell of the original pool.
3. A positive entry requires exactly one marked parent up to
   agreement.

A live fixed left factor shifts a union injectively. With the
union on the left, a [positive match](BranchPoolCollision.lean)
against a live middle row forces all its members to agree. A
silent middle row cannot give a hit in the other surviving forms.
This also handles products in which both factors vary.

On $D_F$ the third form is always blank. Every success supplies
two distinct children. A transformed union with those two members
cannot itself be live. Hence [any expression that ever becomes
live](BranchPoolLive.lean) is fixed. To give $A_F$ it would have
to be live on a singleton and blank on the empty input. The
entrywise comparison is therefore a real additional operation
if it is permitted before a product.

### How many observations does a decision need?

For the parent pool, the [diagonal product](BranchPoolSignal.lean)
with its transpose detects **exactly one** marked parent. Its
positive entry works for all singletons at the given level.
It is silent on both the empty input and every multiple marking.

Let $C$ be any collection of binary markings including the empty
input and all singletons. The [exact criterion](BranchPoolExact.lean)
for deciding presence from $A_F$ in at most $h$ observations is

* $h$ covers all $d$ individual questions, or
* there is a set of $k<h$ parents such that every input in $C$
  missing this set marks at most one parent.

For necessity, follow the route on the empty input. Each observation
either depends on just one mark there or agrees with the empty
answer on every multiple marking. If the first kind accounts for
the entire path, every singleton must be covered. Otherwise the
individual questions retained on this route number strictly less
than $h$. Every multiple marking must hit at least one of them.
For sufficiency, the diagonal question handles all singletons.
The retained parents catch every remaining success. No mark set
is filtered before taking that product.

With eight parents the difference is visible already.

| Allowed markings | Parent pool | Both children |
| --- | ---: | ---: |
| Empty or singleton | 1 | 8 |
| Also allow all pairs containing one designated parent | 2 | 8 |
| All independent marks | 8 | 8 |

For the middle row a single parent catches every allowed pair.
No zero-parent set does. For the last row, the
[complement argument](BranchPoolFull.lean) shows that at most one
parent can be omitted. Eight is also the measured width of all
independent marks. With both children, [every cell](BranchPoolLiteral.lean)
is constant or reads one parent on every marking. The empty route
must therefore examine all eight to exclude the singletons.

### What if we return each member separately?

There is a [single operation](BranchPoolUnion.lean) on tables
that needs no list of members, choice of a root or knowledge of
the level. For any input $T$, define

$$
  M(T)(i,j) \iff
    \exists U\text{ live},\quad
    U\text{ and }T\text{ share a positive cell}
    \quad\land\quad (U\star U)(i,j).
$$

A positive cell shared by two live tables forces them to agree.
Thus $M$ agrees with the original square on each live table.
It also commutes with arbitrary unions, including the empty one.
Every operation with these two properties agrees with $M$ on
every pool of live members. Commutation is a comparison of
operations here. The witness satisfies it by proof. The original
whole-row square does not always satisfy it.

For [both children of each marked parent](BranchPoolUndo.lean),
$M(D_F)=A_F$ for all stable markings. With arbitrary marks on the
children, the [parent is marked](BranchPoolLower.lean) exactly when
one or both of its children are. For binary child markings, copying
that mark back to both children [restores the original table](BranchPoolSymmetry.lean)
if and only if the marks were invariant under the compact exchange.
This gives a precise distinction between retaining existence and
retaining every earlier answer.

For stable markings, one [entry of this new output](BranchPoolEntry.lean) reads the
disjunction of two fixed unit-row entries of the child union.
On independent child markings [no cell of any product expression](BranchPoolTwo.lean)
can give this same answer. With one parent, the empty input,
the two singletons and the marked pair already exhibit the difference.

[Repeating the operation](BranchPoolExtension.lean) $n$ times on a
pool at depth $n$ gives an exact rule for every marking. An output
cell is positive exactly when some member was marked and the
corresponding base cell is positive. A fixed unit-row cell therefore
detects presence. Every operation with the
two properties above needs at least $n$ repetitions for a cell to
be positive on every singleton. The lower bound uses the live
ancestors of the singletons. The upper bound uses the common
operation on the actual union.

For eight independent parents this is three repetitions. Expanding
the last observation into its two child questions and continuing to
the initial entries exposes all eight parent positions. The three
repetitions and the eight individual observations answer different
resource questions. No unit price for a return of a whole union
has been derived.

### Which comparison survives across families?

For contact inputs the common measured size is $n+1$. Both
presentations determine exactly the same records. With $A_F$,
each [original stage reading](BranchPoolStage.lean) can be reproduced
by a cell of an allowed expression. Checking a supplied witness,
returning a witness on success and deciding existence each take
at most $n+1$ binary observations for each legal request. Checking
may use a different inquiry tree for each supplied candidate.

On $D_F$ even unrestricted product nesting gives
[exactly the individual tests](BranchPoolCompare.lean) in the
sense of attainable answers at every observation count.
[One family](BranchPoolFamilies.lean) admits a single polynomial
observation bound for checking. Neither construction nor decision
admits such a bound across that family on this presentation. Both
unions have the same measured information content.

The [paper's interface question](../../papers/determining-algorithmic-complexity/tex/main.tex#L248)
now has a concrete case. Is the entrywise reassignment available
as one whole table for the next product, and what branches does
that require? Its individual entries are accessible in either
direction. Its whole action is outside this product calculus.
No price for assembling it or matching a row was assumed.
Neither presentation has been selected as the universal one for
arbitrary diagrams. The [family comparison](BranchFootReturn.lean) addresses what happens when branching counts the original contacts.

## Can the middle row itself be read?

The product already asks for a match. Keep the name of that row
as the output column. Write $E(x,y)$ for row agreement in $Q$ and
$A(x,y)$ for [the direction test](../Directions.lean#L8). The
[graph of the middle row](BranchMatchGraph.lean) has an exact
description on arbitrary tables, including ones with no matching row.

$$
  (T\star E)(i,z) \iff
  \forall k,\ T(i,k)\leftrightarrow Q(z,k).
$$

For any continuation $B$, a hit of $T\star B$ at $(i,j)$ is now
equivalent to a hit of this graph at $(i,z)$ together with $B(z,j)$
for some $z$. No representative of a row has to be chosen.

[Testing a proposed probe on $Q$ alone](BranchMatchProbe.lean)
suffices. It gives this graph for every $T$ exactly when $Q$ read
through that probe gives $E$. If the probe respects row agreement
in its first argument, it must itself agree with $E$.
The [two recovered relations](BranchMatchBase.lean) have no
matching row or column at all. They are outside the earlier choice
of fixed live or blank tables. Both occur in the definitions used
by the datum. Making them available as tables in subsequent products
is the change in the observation rule tested here.

### Which mark patterns can the origin distinguish?

Start with the unchanged union of marked tables $T$. Read its
unit row at the origin after one and two products with $E$.
The [first hit](BranchMatchSignal.lean) says there is no mark.
The second says the marks are not confined to one parent up to
agreement. For binary markings the resulting answers are

| Marked parents | $(T\star E)(e,o)$ | $((T\star E)\star E)(e,o)$ |
| --- | --- | --- |
| None | Yes | No |
| Exactly one | No | No |
| Two or more | No | Yes |

Indeed the first graph contains the origin exactly when the incoming
row is empty. For one marked parent, it contains the actual matching
row. Two distinct marked parents cannot simultaneously match, so
the graph row is empty and the next origin test succeeds.

For the union $D_F$ that copies each mark to both children the
middle case is impossible. For [every right table](BranchMatchWindow.lean)
the exact equation is

$$
  (D_F\star B)(e,j)
  \iff
  \text{no parent is marked}\ \land\
  \exists z,\ \operatorname{Origin}(z)\land B(z,j).
$$

So the first product can never give a hit at the unit on a
nonempty copied marking. At every recovered doubling level, one
fixed cell of the twice-composed expression decides presence on
binary copied markings. The equation makes no claim that comparing
the entire incoming row costs one branch.

### Can further products locate the mark?

Allow the copied input as often as desired, fixed live or blank
tables, $E$, $A$, arbitrary products and transpose. On **nonempty**
binary markings every resulting cell is [constant or exactly one
parent test](BranchMatchLiteral.lean). This includes markings on
several parents. The proof allows tests that distinguish the empty
marking.

The [classification](BranchMatchForm.lean) is by the expression
itself. A fixed live factor transports entries. A transported union
retains distinct members with each cell pulled back to an original
position. The other expressions give a fixed table on each of
two collections separately, the empty markings and the markings
with at least two distinct members. The fixed table either has no
matching row or column, with controlled origin readings, or depends
only on whether each endpoint is an origin. In the latter case two
representatives suffice to test row emptiness. The two [sides of
a product](BranchMatchProduct.lean) use the same origin. This
closes the comparison under further composition in either order.

### Decide whether a specified half contains a mark

Now use the contact domain, where at most one parent is marked.
At positive depth $n$, the two roots of the base give a
[disjoint split](BranchMatchDivide.lean) of the $d=2^n$ parents
into two parts of size $b=2^{n-1}$. Fix one of these parts. A
candidate succeeds if it belongs to that part and is marked. The
input is still the whole copied union. Its width is still $n+1$.

| Request | Binary observations | Eight parents |
| --- | ---: | ---: |
| Decide whether any parent is marked | 1 suffices | 1 |
| Verify a candidate for the specified half | At most 1 | At most 1 |
| Decide whether that half contains a mark | Exactly $b$ | 4 |
| Return a mark in that half whenever possible | Exactly $b-1$ | 3 |

The [upper bounds](BranchMatchUpper.lean) ask about the parents in
the part. For construction the last untested parent can be returned
by default. When $b=1$, this needs no observations.

For the lower bounds, consider the route which follows the forced
answers on nonempty inputs and says no to each individual question.
It has a [common output](BranchMatchHidden.lean) for every singleton
that avoids the tested parents. If fewer than $b$ parents are
tested, a singleton from each side remains. No one decision answers
both. To return a witness, two different singletons **inside** the
part cannot share the default. This forces all but one of that
part's parents to be tested. The argument applies to any adaptive
route, whether or not an input traverses its entire default path.

[The family comparison](BranchMatchReturn.lean) uses one family and
one measurement on both presentations. Take the legal requests
for which each supplied candidate can be checked in one observation
on the copied presentation with row agreement and direction available.
The checking tree can depend on the candidate. With the parent union,
ordinary product observations admit polynomial bounds for checking,
construction and decision. On the copied presentation no polynomial
observation bound works across that family for construction or for
decision, even with a separate tree for each request. The proof
doubles the successor of each proposed schedule and applies the
earlier gap to this larger schedule. A request about half the
parents then defeats the original offer at the selected positive
depth. A schedule offering nothing at the selected depth already
fails there.

This settles the effect of exposing the middle row for these
products. Returning each member separately still supplies another
route. Which interfaces can realize those returns across arbitrary
diagrams, and how many fundamental branches they require, remains
open.

## Can both children be read together?

With eight parents, suppose at most one is marked. The input contains
both children of the marked parent, or it is blank. Consider asking
whether the mark is in a particular half. Under the fixed $Q$ matching
rules this takes four observations in the worst case. On the same
input, [two successive squares and one cell](BranchTwinHalf.lean)
suffice when the matching reference keeps both faces. The first
square uses the copied input twice. The second uses that result twice.
Neither step filters the input or picks one of the children.

### Which reference works?

Write $K$ for the selected compact incidence table and put

$$
G = Q \cup K, \qquad
D(U) = U \cup (U\star_Q K).
$$

Here $\star_H$ is the existing operation of matching a full row
against $H$ and looking up its name in the second table.
The two summands of $D(U)$ are precisely the two live roots of
$U\star_Q U$. In particular $D(Q)=G$.

[Row agreement in $G$](BranchTwinRows.lean) identifies exactly the
two opposite row names, modulo agreement already present in $Q$.
[Every direction test](BranchTwinAxis.lean) has the same answer as
before. The original paired motions therefore give
[the same row and column views](BranchTwinViews.lean) in $G$ and
$D(U)$ for every live $U$. Conversely, suppose a candidate reference
contains every contact of $Q$ and has the views of $D(U)$. It
[must agree with $G$ at every cell](BranchTwinReference.lean).
This uniqueness statement uses both comparisons. For a blank
input there is no identification of the reference from that
observation alone.

The row test itself changes. In $Q$ two distinct positive columns
suffice to identify a row. In $G$ [each such pair](BranchTwinPair.lean)
also fits another row. A [third distinct positive column](BranchTwinThree.lean)
pins the complete row. Distinctness here means distinct rows in $G$.
Every inhabited row has such a triple. A positive product entry is
[equivalent to a common middle row](BranchTwinWitness.lean) matching
three positive columns and giving the requested output contact.
This counts supplied positive columns for certifying a match. It
leaves open the work of locating them and the middle row.

### The return through both faces

The [product law](BranchTwinProduct.lean) is

$$
D(U)\star_G D(V)=D(U\star_Q V).
$$

Say $B$ represents $A$ if both are blank or $B=D(U)$ for a live
root $U$ of $A$. [Every named parent](BranchTwinTotal.lean) has
a unique representation and agreement is reflected. The actual
[copied input](BranchTwinInput.lean) represents the parent union
on every contact record. The [two products](BranchTwinMultiply.lean)
and [reversing both tables](BranchTwinFlip.lean) preserve this
correspondence. Each cell on either side translates to
[one fixed cell on the other](BranchTwinCells.lean), chosen before
the input.

Starting with the copied table $B_0$, use

$$ B_{h+1}=B_h\star_G B_h. $$

[Each stage](BranchTwinChain.lean) represents the corresponding
parent ancestor. On all represented sources, the height at which
a single cell can test membership in a given level is
[forced](BranchTwinHeight.lean). With the input restricted to
contact records, every contained level has a
[one-cell test at its own height](BranchTwinPart.lean).

[Descending routes](BranchTwinPath.lean) use the same stage order
for every request. At height $n$, the permitted questions follow
stages $n,n-1,\ldots,0$ with the next cell allowed to depend on
earlier answers. Thus one may retain the $n$ squares and use at
most $n+1$ cell observations along a path. A route exists exactly
when each pattern of marks allows a common answer across all its
names. [Returning the full record](BranchTwinExact.lean) requires
$n+1$ observations even if their order is unrestricted.

This gives [checking, construction and decision](BranchTwinReturn.lean)
at the measured width for every legal contact request, including
the family for which the two latter bounds fail with fixed $Q$
matching. These are existence statements about routes on contact
records. Their depth counts binary observations. Charging a
full-row match, finding the cells or constructing the route from
a description of a request requires further results. This depth
bound is compatible with the [separation by original contacts](BranchReturn.lean#L7193).

## How many stages does a shortcut need?

Consider eight possible parents. There is at most one mark, and the
input contains both children of the marked parent. A blank input is
also possible. On that input the candidate request accepts any parent.
Full recovery must distinguish a blank from every mark.

| Highest available square | Parts left | Detect any mark | Return a candidate | Recover the record |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 8 | 8 | 7 | 8 |
| 1 | 4 | 4 | 4 | 5 |
| 2 | 2 | 2 | 3 | 4 |
| 3 | 1 | 1 | 3 | 4 |

The last three columns give the **least worst-case numbers of binary
observations**. One observation is the answer at a fixed cell of the
copied input or an available square. At each node of the route, the
choice of stage and cell may depend on all preceding answers. The
last square halves the number of questions needed for presence. It
saves no questions on either of the other tasks.

### What an earlier question reveals

At depth $n$ allow stages $0$ through $h$ and write $j+h=n$. The
[ancestor table](BranchReachProjection.lean) at this cut is the
union of the marked parts. There are $q=2^j$ parts, each containing
$b=2^h$ parents. A [single cell](BranchReachMark.lean) reads each
part. Conversely [every cell at the cut](BranchReachCell.lean)
is silent or reads one of these parts. At any earlier stage a
[positive answer](BranchReachLocal.lean) still requires a mark in
one fixed part.

Follow the route as long as its questions receive negative answers.
Each answer can touch at most one part. After fewer than $q$
questions [one continuation](BranchReachLate.lean) must still work
for a blank and all $b$ marks in one untouched part. With no questions
left it cannot report presence. With $h$ questions left it cannot
return the full record, since there are $b+1$ distinguishable records.
The argument applies to an arbitrary route, including one which
tries to reconstruct a later reading using earlier stages.

### What a route can save

A [scan](BranchReachScan.lean) of the $q$ parts decides presence.
A positive answer followed by a [descent](BranchReachPick.lean)
of height $h$ finds the parent. For a candidate one can [omit a
part](BranchReachMake.lean) and descend in that part if all other
answers are negative. This works even on the blank.

Conversely, take any candidate route. Let $T$ be its output on the
blank input. [Ask about $T$ first](BranchReachExtra.lean). A yes
returns the full record. After a no, use the original route with
the contacts of $T$ removed from every output. A blank then gives
the empty table. A different marked parent has no contact in common
with $T$, so it survives intact. No extra observation is needed
to decide which leaf to change.

Together these give the [three exact minima](BranchReachSharp.lean)
$q$, $q+h-1$ and $q+h$. [Checking a proposed parent](BranchReachCheck.lean)
uses one question even on the unsquared table. [Every legal request](BranchReachTasks.lean)
admits checking, construction and decision within $q+h$ observations.

### The family comparison

Allow the input at every depth and let $C(d,h)$ specify which further
stages are available at parent count $d$. The route may choose any
permitted height up to the input depth. The comparison holds **for
every** such relation. At the previously recovered input width $n+1$,
[checking transfers to construction](BranchReachFamilies.lean)
for all families exactly when one generated polynomial allowance can
cover the remaining $q$ at some available cut for each depth. The
same threshold governs checking to decision and construction to
checking. The allowance is shared across depths. A different
polynomial for every individual instance would not give this result.

[Access through the first half](BranchReachHalf.lean) fails the
criterion. There $h\leq j$, so $b\leq q$. If a polynomial covered
$q$, its square would cover $qb=2^n$, contradicting the previously
derived growth bound. [Access through the full height](BranchReachFull.lean)
satisfies the criterion with $q=1$. The [same family](BranchReachReturn.lean)
checked with one question separates construction and decision in the
first comparison and admits all three routes in the second.

The cut measures which tables can be read. The proof does not supply
the work needed to materialize a square, find the three positive
columns of a row, or produce a route uniformly from a description.
This comparison treats the chosen stages as available. The
[contact count](BranchRelayExact.lean) measures how many original
distinctions can affect an available reading.

## What does one square reading hide?

Take the last reading in the eight-parent example. With the last
square already available, one answer settles presence. How many
contacts in the input itself would fix that answer?

On the blank, **eight** raw contacts are necessary and sufficient.
On a nonblank represented input, **one** well-chosen positive contact
fixes the entire input up to agreement and therefore fixes every later
square. Finding that contact is a separate question.

### Where the two branches come from

Write $G$ for the union of the two faces. A joint row is a row of
$G$, identified by its values at all columns. A represented input
$B$ is blank or consists of the two children of a live original
table. The definition of the square asks for a middle name $z$
satisfying both conditions

$$
(\forall k,\ B(i,k)\leftrightarrow G(z,k))
\quad\text{and}\quad B(z,j).
$$

Fix the target $(i,j)$ first. Call a middle name possible if some
represented input satisfies both conditions there. A positive raw
contact [identifies the original table](BranchRelayCell.lean).
Consequently, for a possible name, [the right contact alone](BranchRelayTest.lean)
forces the whole left comparison. This implication uses the two
children on the same input.

At a cell which can be positive, [exactly two joint rows](BranchRelayTwo.lean)
are possible. One may [prepare both](BranchRelayPrepare.lean)
before seeing the input. Every admissible choice of roots gives the
same two rows up to agreement and exchange. The square is positive
exactly when one of the two raw contacts in column $j$ is positive.
They cannot both be positive.

### Repeat the comparison

Follow these possible rows backwards through $n$ squares, keeping
the column fixed. The [endpoints](BranchRelayWalk.lean) correspond
exactly to the original tables at the recovered level $d=2^n$.
Their [number](BranchRelayCount.lean) is $d$ and the [least width](BranchRelayWidth.lean)
of a lossless binary description of one of these rows is $n$.
[Reading that column](BranchRelayUnfold.lean) at all the endpoints
gives the answer. At most one distinct endpoint can succeed.

Now let a proposed list name any raw contacts, even in other columns.
Repeated contacts are allowed. A slot can have several names provided
they give the same answer on every represented input. Suppose that
agreement with the blank on these slots suffices to keep the output
negative. Each of the $d$ original tables giving a positive answer
must hit some slot. A single slot cannot serve two distinct originals,
since a hit pins the original. This [forces at least $d$ slots](BranchRelaySilent.lean).
The [endpoint list](BranchRelayExact.lean) attains the bound on the
blank and works for every represented input.

Thus a returned row can have a short name even when fixing a blank
answer requires many contacts. This measures the information needed
from a specified presentation. It leaves open how to charge other
ways of supplying the same answer.

## Can we read the cost from the answers alone?

For the blank and the records with a single marked parent, **yes,
when the route reads original cells**. The result applies to every
legal request on those records, including requests with several
acceptable answers or none.

Fix a definite question that respects agreement of marks. Ask it
on the blank. Then mark each possible parent in turn, counting the
distinct parents that change the answer. Call this the change count.
It depends only on the answers to the question. The
[exact cost theorem](BranchFootScore.lean) identifies it with both

* the least worst-case number of raw readings needed to answer the
  question on every represented input
* the least number of raw contacts whose agreement with the blank
  fixes the answer there.

Repeated names of the same parent count once. The [index of the
changed parents](BranchFootChanges.lean) is derived from the recovered
counting laws. No choice of route enters the index.

### Three counts for one request

[For any allowance](BranchFootTasks.lean), checking, construction
and decision each fit precisely when the corresponding count fits.

| Task | What to count |
| --- | --- |
| Check a proposed answer | For each possible answer, count the parents whose individual marks change its acceptance. The allowance must cover every answer. |
| Construct a candidate | Choose one candidate valid on the blank. Count the parents whose individual marks leave some answer available but invalidate this candidate. Some choice must fit the allowance. |
| Decide existence | Count the parents whose individual marks change whether any answer is available. |

When there is no accepted answer, every eligible candidate is
allowed as a construction output. This convention matters for the
[choice of a default](BranchFootDefault.lean).

For example, suppose both answers are accepted on the blank.
Parents 1 and 2 individually accept only A, parent 3 only B, and
parent 4 neither. Checking A can require two readings. Checking B
can require three. Choosing A as the default fails only on parent 3,
so a single reading suffices for construction. A single reading
of parent 4 decides existence. The two one-reading tasks ask
different questions.

In the eight-parent example only the marked parent is accepted.
Checking a particular parent changes at just that parent. A default
candidate fails at the other seven. Existence changes at all eight.
These give the raw minima 1, 7 and 8.

### What if a question is itself a shortcut?

Allow an adaptive route to ask **any** definite question respecting
mark agreement. Each question can have its own list of raw contacts.
The only requirement on that list is that inputs missing it give
the same answer as the blank. A [cell after $h$ squares](BranchFootStage.lean)
always has such a list of length $2^h$.

A positive raw contact [identifies the marks](BranchFootShared.lean).
Thus a positive reading in a list fixes the final output of any
route respecting mark agreement. When the whole list misses, it is
enough to [continue on the branch taken by the blank](BranchFootContinue.lean).
The proof needs no raw continuation for the other branch. Reversing
the argument, [follow the blank through a raw route](BranchFootReverse.lean)
to recover a list fixing its full output.

For depth $k$ with at most $b$ contacts per question, the
[simulation](BranchFootSimulate.lean) gives at most $kb$ raw readings.
It preserves the whole output up to entrywise agreement. Even for
a [nonunique output](BranchFootTransfer.lean), the product must
therefore cover the raw minimum. In particular, for $2^n$ possible
parents, detecting any mark requires $kb$ at least $2^n$.
The bound is on the product. A small depth alone can hide a question
whose answer depends on many parents.

### What persists across depths?

If a generated polynomial allowance covers both the depth and each
question's list, its square covers the raw cost. Conversely, a raw
route is [already allowed](BranchFootEmbed.lean) within the same
depth. The [three change counts](BranchFootIntrinsic.lean) therefore
characterize the three family bounds in this comparison.

At the recovered contact width $n+1$, [one family](BranchFootReturn.lean)
has bounded checking while both construction and decision exceed
every generated polynomial allowance. Supplying arbitrary square
readings gives all three routes for that same family. The proof
derives the counts inside the datum. Which counts describe entropy
for arbitrary admissible transitions remains a separate question.

## What can a measurement of a transition distinguish?

The paper asks whether constructing and checking a witness can incur
different costs. The operations in the datum make a prior question
precise. What does a transition do to the pairing that measures it?
The [public comparison](BranchReturn.lean#L258) also asks whether
changing a measurement that respects composition can distinguish
additional witnesses.

### Measure both arguments with the same table

Write $Ru$ for a row matching $R(u,-)$ against $Q$. Equalities of
points below are up to row agreement and equalities of tables are
entrywise. Take $R$ with the original views. Put
$$
D(R)=R\star R^\top .
$$
There is [exactly one table](BranchTransport.lean#L47) with the
original views carrying every ordered pairing to its new value.
It is $D(R)$. If $x=Re$, then
$$
[Ru,Rv]=D(R)[u,v],\qquad D(R)e=[x,x].
$$
Testing at $(e,e)$ forces the action at the unit. The two view
conditions then force the whole table. Both orders of the product
give the same result, and the transport of a product is the product
of the transports. The range is precisely the tables with the
original views and a diagonal contact. Call these **positive**.
On positive tables $D(R)=R\star R$.

Suppose $T\star T=R$. The [magnitude](BranchMagnitude.lean#L35)
$M(R)=D(T)$ is independent of the choice of $T$. Indeed it is the
unique positive square root of $D(R)$. The formula in the theorem
takes every cell seen in at least one $D(T)$. Existence of a return
and agreement of all these tables are proved separately.
The magnitude itself respects composition and fixes the positive
tables. At the unit its action is exactly the first positive-root
request in the earlier construction.

### One extra return recovers the positive solution

Let $d=2^n$. Given a table at depth $n+1$ above $R$, its action
raised to $2d$ gives the action of $R$. The
[extraction theorem](BranchExtraction.lean#L19) states
$$
T^{2d}=R\quad\Longrightarrow\quad
D(T)\text{ is the unique positive }U\text{ with }U^d=M(R).
$$
Here powers abbreviate the verified power of the unit action. The
proof supplies such a $T$ from the local return. It accepts every
other $T$ passing the same verification. If $R$ is positive, then
$M(R)=R$, so this produces exactly its positive solution at depth
$n$. Conversely each such positive solution is realized this way.
The extraction uses transposition and one whole-row composition on
the supplied table. The extra return has its own construction problem.
This equivalence gives no free source of deeper witnesses.

### Test all positive readings that respect composition

Consider every operation $F$ from tables with the original views to
positive tables, preserving table agreement and products. The proof
constructs two such operations, $D$ and $M$. It also gives a
[nonconstant example](BranchDifferent.lean#L18) at the doubled unit.
No $F$ is supplied as part of the datum. Within this comparison,
[the factorization theorem](BranchFactor.lean#L19) gives
$$
(\forall R,\ F(R)=F(R^\top))
\quad\Longleftrightarrow\quad
(\forall R,\ F(R)=F(M(R))).
$$
If the reading also fixes positive inputs, the only such invariant
reading is $M$. This is a characterization of a specific measurement.
It leaves open which measurements enter the cost of a task.

The [power comparison](BranchEdgeDepth.lean#L19) works even without
invariance under transposition. For $T^d=R$ and $U^d=S$,
$$
F(T)^d=F(R),\qquad F(T)=F(U)\iff F(R)=F(S).
$$
The forward implication uses multiplication. The converse cancels
positive squares, once per doubling. Consequently **all** terminal
witnesses at a fixed input and depth give the same value under every
reading in this comparison. None of the proofs of cancellation or
extraction counts the alternative witnesses.

### Compare both directions of the same transition

For two same-view tables $R,S$, the [transition](BranchEdge.lean#L19)
$A$ satisfying $R\star A=S$ exists and is unique up to agreement.
Every intermediate table gives the same composite transition.
If $T\star T=R$, the operation from $T$ back to $R$ is $T$ itself.

For opposite transitions $A$ and $B$, respectively from $R$ to $S$
and back, [the readings satisfy](BranchReverseScale.lean#L18)
$$
F(R)\star F(A)=F(S),\qquad F(A)\star F(B)=Q,\qquad
F(A)=F(B)\iff F(R)=F(S)\iff F(A)=Q.
$$
The identity for composition is $Q$. In particular opposite readings
are reciprocal. For the transition from the unit to its double,
the two magnitude readings differ. [Both actual contact tables](BranchUnitScale.lean#L19)
give the unit reading, as do all their verified terminal witnesses
and both directions of the transitions to them. The ordered contact
distinguishing the compact witnesses still exists.

This locates a limitation of measuring complexity by the composite
transition alone. Any positive multiplicative reading of that transition
loses the branching distinction here. A cost attached to acquiring
intermediate data or crossing supports might still distinguish different
ways to realize that transition. The datum has not yet identified such a
cost or required it to be multiplicative.

## Identifying a row and identifying a table

The views fix more than a list of positive entries. For a candidate
row of $Q$ tested **only** by individual contacts, one positive test
always admits a wrong row. Any two positive tests having distinct rows
determine the whole match. Such a pair exists on every nonblank row.
One shared positive entry fixes a **whole table** if both
tables obey both view conditions. The competing row for the first test
cannot be used to build a competing same-view table. The proofs also
show that all blank rows match exactly the origins.

Write $x\sim y$ for agreement on every comparison. All uniqueness below
uses this equality. Take a table $R$ with the same views as $Q$. The
intermediate name $v$ in [ReadThrough](../profiles/RHViews.lean#L31)
must satisfy $R(x,i)\leftrightarrow Q(v,i)$ for every $i$. Given two
contacts $R(x,s)$ and $R(x,t)$ with $s\not\sim t$, the proof gives

$$
\bigl[\forall i,\ R(x,i)\leftrightarrow Q(v,i)\bigr]
\quad\Longleftrightarrow\quad Q(s,v)\land Q(t,v).
$$

The right side is the shared-contact relation already used in
[the direction test](../Directions.lean#L8). Here is what changes with the
two rows being tested.

| Joint observation | Forced consequence |
| --- | --- |
| A repeated row | It still allows the original contacts. At the unit an entire transverse coordinate is free. |
| Two different rows with a common contact | Exactly one witness row survives. Any further collection of required contacts can only keep or remove it. |
| No common contact | The common reading constructed below is blank. Even two inhabited rows can give this case. |

The [examples](BranchCoordinates.lean#L48) realize all three at the same
unit. [The second contact](BranchMatch.lean#L19) is obtained by adding a
perpendicular vector of the same nonzero squared length. The candidate
row changes while the old positive entry survives. The same argument
with the roles exchanged gives a wrong candidate for every proposed
single positive test.

## What the paired faces force

Write $[x,t]$ for the pairing recovered from the solution. Seek a point
$p$ where the two inputs agree and which reproduces **every** reading they
share. For each pair $x,y$ the [proof](BranchPin.lean#L34) constructs
such a point. [Uniqueness](BranchPin.lean#L55) follows by comparing any
two candidates at one another. Exchanging the inputs preserves both
requirements. The invariant is therefore a row independent of their order.

Put $a=[p,p]$. When $p$ is blank no common contact can have reading one.
Otherwise [normalization](BranchNormal.lean#L21) constructs $v$ satisfying
$av=p$. Both inputs have contact with $v$. The equation selects a row
even when the contact alone allows several. For the row match above,
apply this construction to $s,t$. It gives the intermediate row used
for every later reading, independent of the original pair chosen.

The [two faces](BranchFaces.lean#L19) share the same unit up to row
agreement. Their contact tables disagree at $(e,e)$. Agreement of a column of $L$ at $v$ with a column
of $K$ at $u$ for **every** input is equivalent to $v+u=0$. Thus the
witness on the other face is forced up to its row. Two successive
whole-row readings through $K$ recover $Q$. On both faces, the
[additional contacts theorem](BranchCommon.lean#L18) quantifies over
any collection of further rows, without an enumeration or size bound.

The same [return operation](BranchThrough.lean#L24) on arbitrary tables
with the same views admits one inverse table working simultaneously
for all rows. Every name of the matched row gives identical later
readings. In particular, following whole-row matches cannot multiply
the number of distinguishable intermediate rows.

## Relation to the complexity question

[Determining Algorithmic Complexity, sections 2–5](../../papers/determining-algorithmic-complexity/tex/main.tex#L113)
motivates asking which support a verification needs, how the witness is
obtained, and what changes on moving between supports. The direction
test, the return through a row and the paired readings make these
questions precise here. The proof compares the same witnesses throughout.
It assumes no branching factor, machine, input-length convention,
entropy functional, polynomial bound or identification of either face
with a complexity class.

The proof derives a least support for repeated return within symmetric
families. For finite eligible witness tasks it also determines the least
number of alternatives a final reading must allow. The two selected
faces exhibit a choice that is unique under symmetric continuation and
a choice for which symmetry cannot separate the alternatives.

The two evaluations sharpen the question. An arbitrary test splits
over the two children, but that fact alone supplies no way to combine
all its witnesses into a single candidate. For one fixed entry, the
pairing supplies exactly such a candidate whenever it is live. The
same binary answer can then come from a recursive sum or from a
direct power comparison.

For tests with definite answers, the compact exchange tells us
exactly when the final distinction can be omitted from a description
of those answers. The whole-row return provides an example where
the preceding table alone suffices. The witness entry gives an
example where that projection fails and a separate direct calculation
is available.

For the family obtained by varying a common return, the proof now
separates existence, common choice and preservation of every check.
For variable prohibitions, the proof also identifies the full family
of minimal supports under agreement of the retained entries.
The work required across all admissible ways of obtaining the
answer remains open. External identifications remain separate.

**Why does one family settle the branch comparison?** Equality
would give a polynomial construction bound for every family with
a polynomial verification bound. [The counterexample](BranchFootReturn.lean#L157)
violates that implication. The verification condition alone says
nothing about failure of construction. Some families admit both.

For [the two unions](BranchPoolReturn.lean), the same $2^n$ parents
admit three different readings of that count.

* With independent marks, the $2^n$ individual questions needed
  for presence on the parent union equal the input width.
* With at most one marked parent, the width is $n+1$. One product
  entry on that union decides presence.
* Copy the same mark to both children. The width stays $n+1$.
  Using products with fixed live or blank tables, presence now
  takes $2^n$ observations. Exposing the middle row makes presence
  easy but [still leaves a sharp cost for one half](BranchMatchReturn.lean).

[Returning each member](BranchPoolExtension.lean) takes the third
presentation back to the second in one application. Each of its
output entries on these inputs can be read from a fixed child
position, or is blank. What remains to derive is the branching
needed to supply those entries together to the next whole-row
comparison. The width alone leaves that question open.

## Verification

The 910 files add 1,043 theorems and no new global definitions. The
general proof has 4,308 declarations, exactly the 3,266 in the locked
selection plus 1,042 named theorems. The [closed example](BranchReturn.lean#L8147)
adds the last theorem. It has no arguments and uses the existing model
via `polar_closed`. That model inherits Lean natural numbers. The separate
general replay uses neither the model nor those numbers. Neither proof
adds a Lean axiom or imports Mathlib. The original datum and proof still
use the inherited logical rules listed in the ledger.

See the [premise ledger](DERIVATION.md), [complete statements](../verification/complexity/premises.md)
and [replay](../verification/complexity/replay.txt). From the package root
run the following with the [prepared predecessor](../polarization/README.md#L86).

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B complexity/check_complexity.py
python3 -B complexity/test_complexity.py
python3 -B complexity/check_complexity.py --replay
```

The last command builds the 975 files in a temporary directory under the
shared single-worker guard with both memory limits set to 9,536 MiB.
It checks the compiler and predecessor proof data, uses the original
direct-cycle patch on the temporary copies and replays the result at
trust level zero. The comparison rejects a corrupted proof.
