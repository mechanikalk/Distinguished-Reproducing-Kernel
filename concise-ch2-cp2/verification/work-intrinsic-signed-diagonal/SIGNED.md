# Which adjoint belongs to which geometry?

[Sign theorem](SignedDiagSigns.lean#L76) · [Product test](SignedDiagCycle.lean#L66) · [Construction from incidence](SignedDiagRaw.lean#L96) · [Examples](SignedDiagEntry.lean#L82) · [All new statements](signed-inventory.md) · [Kernel log](signed-replay.log)

## The adjoint depends on the form

Write \(h(x,y)=x_1y_1^*+x_2y_2^*\) and \(H_\pm((s,x),(t,y))=st^*\pm h(x,y)\). These are the [two forms on recovered scalar codes](JointBasics.lean#L42). The sign table is forced for every nonzero \(v\) in the two spatial coordinates.

| Homogeneous generator | Positive form \(H_+\) | Indefinite form \(H_-\) |
|---|---|---|
| Hyperbolic \(B_v(s,x)=(h(x,v),sv)\) | self-adjoint | skew-adjoint |
| Compact \(C_v(s,x)=(-h(x,v),sv)\) | skew-adjoint | self-adjoint |

For instance \(B_v(0,v)=(h(v,v),0)\) and \(C_v(0,v)=(-h(v,v),0)\). Comparing either output with \((1,0)\) produces the same nonzero reading in both forms for that generator. Consequently a competing sign would force a nonzero reading to equal its own negative. [Lean rules this out](SignedDiagSigns.lean#L41) and [constructs a nonzero direction](SignedDiagSigns.lean#L100) on every returned table. Both generators are skew-adjoint with respect to their own geometry's form. The positive form distinguishes them as self-adjoint and skew-adjoint, respectively.

This is an algebraic statement in homogeneous coordinates. It uses the compact and hyperbolic signs of the recovered forms. It leaves open the identification of the carrier with a complete analytic geometry and the construction of continuous flows.

## What couples the two sides?

[The own-form test](SignedDiagNative.lean#L81) applies to a total relation on triples. Its image of the time basis vector must have zero time component, and its images of the two spatial basis vectors must have zero spatial components. Against these three columns it must satisfy skew-adjointness for its own form. These are tests on candidate operators. No linearity or second adjoint identity is included in them. The proof recovers the direction from the base image and determines every output by three comparisons. Both adjoint identities follow on all inputs. The [earlier linearity result](JointLinear.lean) then applies.

The two individual tests do not distinguish the underlying scalar model. For this purpose use [one coupled product trace](JointTrace.lean#L43). Take \(q=B(1,0)\) with nonzero spatial component and let \(\pi\) read the spatial components. Test both equations
\[
   \pi CBq=\pi BCq,\qquad \pi C^2q=-\pi B^2q.
\]
The two equations do different jobs. Once the axes determine \(B_v\) and \(C_w\), write \(n=h(v,v)\ne0\). The mixed products give \(n w=-h(v,w)v\). Thus \(w=i v\) with \(i=-h(v,w)/n\). Since \(h(v,i v)=i^* n\), the first equation gives \(i^*=-i\). The spatial squares now give \(i^2 n v=-n v\), which forces \(i^2=-1\). The [formal calculation](JointTrace.lean#L52) uses the recovered nonvanishing and cancellation laws.

[Recovery](SignedDiagCycle.lean#L66) gives one phase \(i\) satisfying \(i^*=-i\) and \(i^2=-1\), with \(C=iB\) on the two tested relations in recovered equality. The same phase works for any ordered product of the corresponding directions. For example
\[
 C_{iv}B_u=B_v C_{iu}, \qquad C_{iv}C_{iu}=-B_vB_u.
\]
The [two orientations](OrderedPhase.lean) differ by sign. Orthogonality of \(v\) and \(iv\) refers to the symmetric part of \(h\). Their Hermitian pairing need not vanish.

[The real example](SignedDiagCycle.lean#L89) has both distinct generators and the exclusive sign table. No pair of total relations on it can pass the own-form checks and the trace simultaneously. The trace is equivalent to the [cycle condition](SignedDiagCycle.lean#L52) on returned tables. This gives a concrete separation from that real example. A complete complex field has yet to be selected.

## How much of the old table must be preserved?

Write \(K\) for the compact table, \(L\) for its negative companion and \(Q=\mathrm{Links}(K)\). A leg is a relation. To cover the carrier it must be total and onto. For a pair of covering legs \(M,N\) require the following.

1. For every simultaneous exact symmetry \(D\) of \(K\), taking \(M\) then \(D\) gives the same comparison row as taking \(D\) then \(M\).
2. For \(M(x,u)\) and \(N(y,v)\), require \(Q(x,y)\iff Q(u,v)\). This tests just the zero entries.

On a returned table these conditions [characterize a linked pair](SignedDiagConserve.lean#L34). The proof [uses an axis reflection](SignedDiagSymmetry.lean#L34) and conjugates it to other directions. [Commutation by the second leg](SignedDiagBinary.lean#L35), line preservation, and action by a common multiplier follow. [Every label is conserved](SignedDiagConserve.lean#L60) on both tables, in both argument orders, including poles. The first condition still quantifies over the exact symmetries of the whole compact table.

For each nonzero negative diagonal output \(d\), ask for such a pair with \(M(e,z)\) and \(M(z,d)\) for some \(z\). A constant row identifies the origin and unit in the [unmarked formulation](SignedDiagConserve.lean#L73). Under the partner condition this test is equivalent to [extension of finite histories](ScriptSignHistory.lean#L35). Each finite nonempty history of linked pairs gains a fresh pair whose two legs, used twice, reproduce all arrows of an old pair with their exact endpoints.

## Constructing the pair before choosing a degree

[The incidence formulation](SignedDiagRaw.lean#L35) takes \(Q,e\). It uses symmetries preserving all probe readings and the unpowered negative diagonal \(1-h(x,x)\). For each live diagonal output there must be a leg reaching it by two successive uses from \(e\). The leg may depend on the output. Neither a cubic nor a family classification occurs in this test.

* [The radius proof](SignedDiagRadius.lean#L99) reduces the calculation to square roots of \(1-n\) for represented norms \(n\). The gap at \(n=2\) gives the phase. For a norm \(a\), the complementary norms \(1/(1+a)\) and \(a/(1+a)\) give a self-adjoint root of \(a\) by taking a ratio. The gaps also classify every point relative to the unit.
* [The reciprocal proof](SignedDiagNegative.lean#L32) works directly on the other table. For a live gap \(b\), a repeated leg gives \(z^2=1/b^3\), hence \((zb^2)^2=b\). The zero gap is handled separately. It suffices to test one ray.
* [Synthesis](SignedDiagRaw.lean#L96) uses `Start Q e f o` and this incidence test. The outputs are the compact cubic, its reciprocal negative partner, the original binary incidence, exact return, finite history extension and the least compact table in the [comparison class](ContactMinimum.lean#L31). The class consists of recognized diagonally closed expansions with two distinct live axis inputs whose unit-column output is exactly the singleton unit. Leastness compares every marked reading with every competing reading. Uniqueness is entrywise for the specified class and marks.
* [For a supplied candidate](SignedDiagSelect.lean#L71), return together with history is equivalent to leastness and the two-step test against the canonical negative partner. For a diagonally closed starting table the [transfer proof](SignedDiagSelect.lean#L34) allows a multivalued input. The proof constructs a least table and does not identify every starting table with that least table.

## Growth and its remaining obstruction

[The unmarked equivalence](SignedDiagEntry.lean#L35) splits the two-step requirement into two jointly tested properties of the same compact table.

* Every diagonal label occurs at a point whose image under every crossing reversal is its opposite. This is [equivalent to growth](SignedDiagSkew.lean#L81) of a central history somewhere.
* For every finite nonempty sample in the first radial hull, the next step contains a greatest reading in the recovered comparison order. Given central growth, [perpendicular pairs alone suffice](SignedDiagEntry.lean#L43). The [fixed-state version](SignedDiagBatch.lean#L173) exhibits a fresh diagonal visible from every old input and retained by every full reply.

An upper bound does not by itself supply an attained greatest reading. The [joint obstruction](SignedDiagGap.lean#L61) and [its consequence](SignedDiagEntry.lean#L96) use the same model. It satisfies exact return, continuing growth in the earlier sense, a unique radial fixed state, the positive mixture test, the phase cycle, sharp decay thresholds and the stated exclusion of a frozen subset. It also attains the least compact table. The stronger finite maximum test fails there. The argument concerns the formal response and order conditions. It does not establish a physical energy cycle or an absolute length scale.

## Foundations and reproducibility

The six new definitions are [commutation](SignedDiagCommute.lean#L34), [two-step reproduction](SignedDiagConserve.lean#L73), [incidence repetition](SignedDiagRaw.lean#L35), [skew representatives](SignedDiagSkew.lean#L33), [own-form skew-adjointness](SignedDiagNative.lean#L43) and [three-axis tests](SignedDiagCycle.lean#L43). They name predicates. Their hypotheses and consequences appear in the [proposition inventory](signed-inventory.md).

[One constructed example](SignedDiagEntry.lean#L82) supplies both inputs to synthesis and fails the stronger all-state law `Repeat.Law`. The general construction still takes the [original start conditions](fold/JointFold.lean#L69) and the repetition condition. The twelve claims in `Start` are grouped as `WeakSketch`, `Commute` and `ContactUnit` and use the nineteen earlier names. The [finite recording](SignedDiagEntry.lean#L71) includes these inputs, the output properties and the recording rule at every finite depth. Writing a record uses a proof of its contents. Recovering a proposition from that record preserves its assumptions. Lean's type theory and kernel remain the logical basis.

### Recorded audit

The [independent build](signed-modules.json) covers 71 theorems and six definitions across 16 new modules. Each has an empty axiom list. All 419 inherited Lean files match the previous snapshot. The 73 general declarations were also checked for independence from the example field implementations. Four example theorems use constructed models.

The [combined proof inventory](signed-closure.json) retains all 15,671 previous declarations. It adds 77 local declarations and three upstream theorems, `Range.escape`, `Range.recovered` and `Range.response_iff`. The [replay](signed-replay.log) checked 15,751 submitted declarations including 11,929 theorems and generated a further 252 recursors. The new kernel environment had zero imports and trust level zero. The deliberately damaged proof was rejected. All 11,929 theorem statements passed the finite-depth membership check under `WholeComparison`.

No Mathlib dependencies, axiom declarations or proof placeholders occurred in the submitted closure. In particular it avoids `Classical.choice`, `propext` and `Quot.sound`. The 42 earlier reports include 4,979 theorem names outside this closure, of which 2,718 had recorded axiom dependencies. The comparison is by name. No axiom-removal claim is made for those earlier results.

### Checking this copy

Run `python3 -B check_signed.py` in this folder for offline verification. It checks the pinned sources, saved reports, import ordering, ownership, module hashes, previous closure and inventory. The [baseline](ContactSelection.zip) contains the earlier development and its audit. No compiled objects are included in the distribution.

For a fresh kernel run in the original verification layout with the pinned sibling dependencies and Lean 4.29.1, use

```sh
ulimit -s 65520
python3 -B replay_signed.py
python3 -B signed_inventory.py
python3 -B check_signed.py
```

For an independent per-module rebuild use `python3 -B verify_signed.py` from a copy with the earlier modules compiled. The rebuild uses a temporary directory. The combined replay ignores the local compiled modules and elaborates the local sources against `TurnAdjoint`, `GrowthModel` and Lean. It then checks the submitted dependencies again in a fresh environment. The local Lean system path and dependency layout are machine-specific.
