# What two-point growth forces in the compact dual

[Two-point theorem](ClosureTwo.lean#L80) · [Thermal criterion](ClosureThermal.lean#L67) · [Both operators](ClosureEntry.lean#L43) · [Existence](ClosureEntry.lean#L104) · [Assumptions](closure-basis.md) · [Proof inventory](closure-inventory.md)

**On a returning table, testing extension on all pairs through one live point suffices for every finite state.** The same test for singletons holds even on a returning table which fails the two-point condition. The extension here preserves old cells and represents comparisons between their outputs by new pairs read forwards and backwards. The precise meaning of extension matters for the selection argument.

## The local test

Write \(K(a,b)=u\) for a cell of the ternary table. Totality and single-valuedness follow on the returning tables considered here. A link \(Q(u,v)\) is obtained by looking for a comparison whose output has a constant row. On a returning table this is the compact zero condition. A linked pair of motions \(M,N\) preserves both orders of comparison when \(M\) acts on one input and \(N\) on the other. Each leg also preserves incidence alignment and is total in both directions.

A probe \(P_M(u,v)\) succeeds if \(M\) can take \(v\) to a neighbor of \(u\). Fix any point \(h\) with a neighbor. For each linked pair, [the local test](ClosureSharp.lean#L36) is the implication

\[
 \big(\exists x,\ P_M(K(x,h), K(h,h))\big)
 \Longrightarrow
 \big(\exists z,\ P_M(K(z,h),K(h,z))\big).
\]

The two sides need only agree about the existence of a successful probe. No phase, field, metric, chosen orientation or preassigned temperature occurs in this test.

[The input predicate](ClosureDatum.lean#L37) asks for the earlier `WholeComparison` condition and this implication at one incident point. Whole comparison requires that every test for a hit or a subtable agree with its universal reading over all full replies. Its definition of a full reply has geometric and reconstruction content. The [expanded inventory](closure-basis.md) makes those assumptions explicit. [An equivalent local description](ClosureDatum.lean#L63) uses the orbit equation with a transverse representative, the one-step axis condition, local orientation, a contact test and the implication above.

### Why one local test has global consequences

1. [Every emitted value](ClosureHeight.lean#L69) can be read at any live point. A free coordinate supplies an endpoint outside any finite set of incidence rows. Reversing that comparison recovers its old reverse as well.
2. [Two arbitrary outputs](ClosureAll.lean#L36) have a common probe profile represented by their product with the second conjugated. Products of emitted cubes are emitted cubes. [Division by the live diagonal](ClosureTwo.lean#L36) reduces this comparison to the local test.
3. [A shared successful probe](ClosureProbe.lean#L44) forces an exact square root. Every nonzero scalar cube \(a^3\) can be tested at the unit. If the reversed reading gives \(u^2=a^3\), division gives \((u/a)^2=a\). This step avoids cancelling a cubic equality.
4. [Conversely](ClosureAll.lean#L51), the recovered square roots give one reversed pair agreeing on **all** probes together, including unsuccessful ones. This recovers the former symmetric-cell, diagonal and finite growth tests. [The global formulation](ClosureProbe.lean#L37) uses no designated marks.

## What grows, and what is unique?

For a nonempty finite state \(S\), let \(E(S)\) denote its emitted labels and \(G(S)=S\cup E(S)\). The statement [`cl_larger`](ClosureBound.lean#L69) requires a finite state \(T\) containing \(G(S)\) with the following properties.

* One common endpoint \(y\) comes from an old diagonal \(K(m,m)\) with \(m\in S\). It bounds all of \(G(S)\) in the recovered comparison order. Its incidence row differs from every row in \(S\).
* [An assignment in the enlarged state](ClosureStore.lean#L60) associates each ordered pair \((u,v)\in E(S)^2\) with exactly one fresh point \(x\in T\). Different pairs get different incidence rows. Each such row lies outside all rows in \(G(S)\). This is a finite construction using [induction on insertions](ClosureAllocate.lean#L70).
* For \(s=K(x,y)\), \(t=K(y,x)\), both \(s,t\) lie in \(T\). All probes on \((s,t)\) and \((u,v)\) agree. In particular \(K(s,t)=K(u,v)\) and \(K(t,s)=K(v,u)\).

The [bound is unique](ClosureBound.lean#L41) among the old diagonal outputs. [It is equivalent](ClosureBound.lean#L56) to visibility of every old point at that response cutoff. The proof establishes uniqueness of the label \(y\). Many choices of fresh representatives and larger states may remain.

On the canonical iteration \(S_{n+1}=G(S_n)\), [the successive bounds obey](ClosureTime.lean#L63)

\[
 y_{n+1}=K(y_n,y_n),\qquad y_n\in S_{n+1},\qquad y_n\notin S_n.
\]

Every index has a unique bounding label. Separately one can [iterate the larger extensions](ClosureTime.lean#L80) for any prescribed finite number of steps. These extensions include the fresh representatives in the next input. [All later states](ClosureTime.lean#L104) retain each earlier cell on the old names under every full reply. No infinite sequence of choices of representatives is asserted.

[Testing just sets \(\{h,x\}\)](ClosureDatum.lean#L94) with one fixed incident \(h\) and all \(x\) suffices. [The singleton construction and counterexample](ClosureSharp.lean#L54) show the sharpness of this test. Ordinary one-step expansion by itself can hold without simultaneous storage. Whether a more primitive formulation of the datum forces this additional requirement remains open.

## Orthogonality and temperature

For any live anchor, [restricting the test to the identity motion](ClosureThermal.lean#L35) is equivalent to the existence of opposite-order outputs that are orthogonal. The antecedent always has a witness. This single test is equivalent both to an ordered four-cycle and to existence of a direction map satisfying both compact-dual product laws.

For \(d=K(x,x)\), the project's response at indices \(a,b\) is a represented squared magnitude \(w\) satisfying \(d^a w^b=1\). The [joint criterion](ClosureThermal.lean#L67) proves that the full local closure holds precisely when the identity test holds and every \(x\) admits at least one response with

\[
 a=2n+1,\qquad b=2m,\qquad 0<b<a.
\]

The indices may depend on the point. Together these conditions yield [responses arbitrarily close to the ceiling](ClosureThermal.lean#L75) with \(a=b+1\) and \(b=2^{k+1}\) for arbitrarily large \(k\).

| Verified model | Identity probe | Required responses | Ordinary expansion | Simultaneous extension for all finite states |
|---|---|---|---|---|
| [Real witness](ClosureLimits.lean#L37) | Fails | Present at \(3,2\) for every point | Yes | No |
| [Witness with both operator product laws](ClosureLimits.lean#L53) | Passes | Missing at the unit for all odd \(a\) and even \(b\) | Yes | No |
| [Closed existence proof](ClosureEntry.lean#L104) | Passes | Present | Yes | Yes |

The second witness has the sharp decay threshold and all responses with \(a=n+2,b=1\). Thus threshold and expansion alone leave a gap. These are algebraic response and order statements. A physical scale, dynamical time and cosmological cycle have yet to be derived.

### The two adjoint signs

[In any returned coordinates](ClosureEntry.lean#L43), the same orientation \(i\) gives the product laws for every spatial direction, with \(i\) and \(-i\) the two choices. Each nonzero direction gives a skew-adjoint hyperbolic generator \(B\) for the indefinite form and a skew-adjoint compact generator \(C\) for the positive form. Their squares are self-adjoint, nonzero and opposite, \(C^2=-B^2\). The [geometry theorem](ClosureEntry.lean#L71) also recovers the two kernels, the earlier start conditions and the response bound.

### Selecting the second mark

[One contact](ClosureMarkReturn.lean#L37) gives a way to recover a correctly scaled transverse mark even when the orbit equation was computed with a different representative. A coupled motion moves \(e\) to a point missed by all partners of \(e\), then to a point sharing a neighbor with \(e\). The [selection theorem](ClosureMarkReturn.lean#L49) forces this second image to be \(e\), and the first image to be a suitable transverse mark. [Doubling the original representative](ClosureMarkGap.lean#L55) distinguishes this from requiring the originally supplied mark to be normalized. [The other local constraints](ClosureMarkGap.lean#L37) already locate both images in their respective orbits on a nontrivial incident table. Deriving the shared neighbor from them remains open.

## Verification and scope

[Lean 4.29.1 replay](closure-replay.log) · [Dependency signatures](closure-audit.json) · [Submitted source](closure-input.txt) · [Historical names](closure-history.json)

* All 103 declarations in 21 new modules have empty axiom lists. These comprise 91 theorems and 12 definitions. Expanding `cl_datum` traces 57 definitions, four structures and their constructors, and 14 logical declarations. The general results use 4,877 declarations including 3,683 proofs, excluding the five roots using explicit models.
* The main import graph and proof dependencies contain no Mathlib or Drk. The parent elaboration library imports older classification modules. All 37 [excluded modules](forbidden.txt), including the four-family search, are absent from the proof dependencies.
* The fresh kernel started with zero imports at trust level zero. It checked 14,753 submitted declarations including 10,933 proofs and generated 253 further recursors. A deliberately corrupted proof was rejected. The membership checks cover all 10,933 proofs with their hypotheses intact. [Readback](ClosureEntry.lean#L84) includes the local and finite-state characterizations and the readback rule itself at arbitrary finite depth.
* The [closed model](ClosureEntry.lean#L104) proves existence without a field hypothesis by reusing the earlier constructed model. The conditional theorems still require the indicated data. The checks take Lean's type theory and kernel as their basis. They leave open full recovery of these foundations from the datum, uniqueness of the scalar field, analytic completeness and uniqueness of the entire geometric solution.

### Historical inventory

Of 7,343 original theorem names, **4,844 now have verified proofs without declared axioms**. The 39 recovered in this step consist of [18 trace proofs](trace/README.md) and [21 decoder and acceptance proofs](accept/README.md). Both supplements restore the original types and universe parameters. They still use some Mathlib, Drk and Batteries declarations and are isolated from the main branch. Counts include conditional results and generated helpers, and differ from the sizes of the replay closures.

| Remaining group | Names |
|---|---:|
| Original types with unresolved axiom dependencies | 2,335 |
| Repaired types awaiting proofs | 9 |
| Other generated helpers awaiting proofs | 153 |
| Unrestricted completeness schemas | 2 |
| Total open | 2,499 |

### Rechecking

From the extracted `work-intrinsic-growth-closure` directory run the portable evidence check.

```sh
python3 -B check_closure.py
```

It verifies source reconstruction, audit evidence, the pinned [previous archive](PairExpansion.zip), the historical partition, both supplements and the manifest. For new kernel replays in the original verification workspace with the installed toolchain and earlier compiled modules, run

```sh
ulimit -s 65520
python3 -B replay_closure.py
python3 -B trace/replay_trace.py
python3 -B accept/replay_accept.py
```
