# Exact return and relational growth

[Growth.universal](ReturnFinite.lean#L146) derives a strict increase for **every nonempty finite set of points** in the recovered compact table. Only the proper [contact test](../ContactRoot.lean) on the incidence relation is needed for the geometry. It remains a hypothesis.

Here a table entry \(K(x,y,z)\) means that comparing \(x,y\) yields \(z\). All three have the same point type. The dynamics under study admits comparison results as available points. For a collection \(S\), its least next collection is

\[
  F_K(S)=S\cup\{z\mid\exists x,y\in S,\ K(x,y,z)\}.
\]

This is a proposed interpretation of state evolution. [Growth.least_step](ReturnLimit.lean#L26) characterizes it by retention and accepting all outputs. Strict growth is absent from the definition. The input slots and output slot have distinct roles. A comparison is counted as present in a collection when all three points are present. A value can already exist in the ambient table while being unavailable in the current collection.

## Why a new value is forced

Write \(D(x)\) for the unique diagonal value of \(x\). The [geometric argument](ReturnDiagonal.lean) gives \(D(x)\ge1\) and \(D(D(x))>D(x)\) on the recovered ray for every point, including points away from that ray. In scalar notation the first value is the cube of one plus the diagonal pairing. For the second comparison the pairing is the square of the first value.

Suppose a nonempty finite collection could reproduce every new diagonal reading as some old diagonal reading. Each point would have a successor in the collection with strictly larger diagonal reading. A finite collection cannot support this strict transitive relation. Equality of the readings is decidable on the ray. This produces a witness \(x\in S\) with \(D(x)\notin S\). Even the diagonal reading of that new point differs from every old diagonal reading.

[Growth.finite_return](ReturnFinite.lean#L111) applies to any exactly agreeing comparison graph. In particular the shared return agrees on every old triple, including the false entries, while the new triple is \((x,x,D(x))\). Any successor accepting the old outputs must include that point. [Growth.finite_next](ReturnFinite.lean#L81) proves finiteness of the entire next collection, so the argument repeats. No ordering of all points, family classification, or chosen enumeration is required.

## Time, bounds and closure

- [Growth.starts](ReturnLimit.lean#L67) starts with the origin read from the table. The first new value is uniquely \(K(o,o)=e\). On the generated ray [Growth.bound](ReturnBound.lean) gives the next maximum \((1+m^2)^3\). In familiar numerals the first maxima are \(0,1,8,274625\). These are labels, with no physical dimensions assigned.
- [Growth.no_recurrence](ReturnLimit.lean#L111) exhibits a new triple between any two distinct ordered finite stages of this generation. A cycle of complete, literally identical finite histories is incompatible with retention and continued novelty. A repeating kernel is compatible with both.
- [Growth.crosses](ReturnCeiling.lean#L22) also treats infinite collections. Starting from any inhabited collection, a process accepting just the reproduced diagonal outputs exceeds every prescribed natural mark on the ray after finitely many steps. The time bound depends only on the mark. This statement concerns the values of the outputs. It allows an already unbounded collection to remain unchanged.
- [Growth.reaches and Growth.fixed](ReturnLimit.lean) identify the union of the origin stages with the least comparison-closed domain containing the origin. This definition uses no clock. The union is a fixed point and [omits the negative unit](ReturnLimit.lean#L97). The full carrier is also fixed. Hence this update alone has multiple fixed domains. This conclusion concerns domains inside one fixed table. It leaves the conditional uniqueness of the recovered table unchanged.

## Energy and scale

The [thermodynamics paper](../../../papers/thermodynamics/README.md) treats admissible evolution on densities. The proof here uses comparison outputs. An identification between these notions of evolution, an entropy production law and a physical radius remain open. In particular the increasing labels do not by themselves prove expansion of a metric universe.

The [boundary and rebranching paper](../../../../papers/finite-boundary-load-cosmological-rebranching/claims.md) motivates the following separate algebraic test. Let \(u\) denote a cell energy, \(\ell\) its length, \(\tau\) the saturation energy density, \(\kappa\) the energy–length product, and \(N\) the capacity.

\[
 u=\tau\ell^3,\qquad u\ell=\kappa,\qquad E=Nu.
\]

[The cell laws](ThermalUnit.lean) use the geometry's products throughout. They reduce existence to a nonnegative solution of \(\tau\ell^4=\kappa\). For the same density and nonzero product the length and cell energy are unique if they exist. The same capacity then fixes total energy. Keeping the length and product fixed forces the density rescaling factor to be the multiplicative unit. With the density free, [two explicit solutions](ThermalUnit.lean#L171) at lengths one and two have a common positive product and a common nonzero capacity. Doubling length halves both energies.

[Growth.exhausts](ReturnBudget.lean#L70) tests an additional accounting convention. It charges one positive cell energy for just one new relationship per step and carries the charges forward without recycling. For a capacity given by a natural mark \(N\), the bill reaches \(Nu\) and its next value exceeds that budget. Each charge exhibits the new returned relationship. The geometric proof provides the novelty. The assignment of a physical cost to it is a modeling choice. The paper allows a general real-valued capacity. The budget theorem covers the integral case.

A physical cycle would still need to explain how energy is assigned or redistributed, how saturation fixes a scale independently of the unknown unit, and how a successor branch inherits the comparisons at a reset. There is no derivation here of a Big Bang, heat death or a numerical physical length.

## Rechecking the result

The [inventory](Declarations.md) links all 49 theorems and seven definitions in eight mathematical modules. The [audit](growth-audit.json) records theorem statements, proof dependencies, module owners and axiom lists. None of the 37 historical family-selection modules supplies a declaration to these proofs. They are still visible on the predecessor's compilation path. The new files use the recovered chart throughout. There are no Mathlib imports or field instances supplied from outside the geometry.

The combined export includes the extension and Contact.select. The checker starts at trust level zero with no imported constants, checks 5,467 submitted declarations, obtains 94 additional recursors from the kernel and checks all 5,561 declarations in the detached archive. The 4,094 proofs include inherited results. A further 4,095 membership checks use the proved propositions and the recording rule itself under the proper contact test. The input test is conditional, and Lean's logic and kernel remain the checking foundations.

From this directory run

```sh
python3 -B replay.py
python3 -B check.py
```

The first command works detached with the pinned Lean 4.29.1 compiler. It reads only CheckGrowth.lean, Growth.proof.gz, pins.json and ../proofs/Datum.lean. The second checks the parent checkpoint, recompiles the eight modules and audit in a fresh directory, compares the proof archive and inventory byte for byte, and repeats the detached replay. The second command requires the local project. The initial audit was recorded with `check.py --record`, which refuses to overwrite an existing record.

The detached reader requires every new theorem name, checks the criterion against the standalone statement, and rechecks each proof term. [The source files](Declarations.md) specify the extension statements. Empty axiom lists and membership checks leave their stated hypotheses intact.
