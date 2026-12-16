# From symmetric input pairs to both adjoint signs

[Closed example](ReturnSymEntry.lean#L73) · [Table test](ReturnSymTable.lean#L37) · [Finite histories](ReturnSymHistory.lean#L62) · [Operators](ReturnSymMixed.lean#L46) · [Inventory](sym-inventory.md)

## Which operator belongs to which geometry?

Work in a single recovered chart. Write \(h(x,y)=x_1 y_1^\dagger+x_2 y_2^\dagger\) and
\(H_\pm((t,x),(s,y))=ts^\dagger\pm h(x,y)\). The sign of an adjoint is relative to the form used for the comparison. The earlier proofs `mf_forced` and `positive_forms_adjoints` give these signs. For nonzero directions the two signs are exclusive.

| Generator | Positive form \(H_+\) | Indefinite form \(H_-\) |
| --- | --- | --- |
| Hyperbolic boost \(B_v(t,x)=(h(x,v),tv)\) | self-adjoint | skew-adjoint |
| Compact rotation \(C_w(t,x)=(-h(x,w),tw)\) | skew-adjoint | self-adjoint |

On a common positive form this gives precisely the proposed split. On each geometry's own form its infinitesimal generator is skew-adjoint. The names CH² and CP² refer to the intended complex realization.

There is also a pair whose signs **agree across both forms**. For a direction map \(D\) satisfying the two ordered product laws, use
\[
 B=B_v,\quad C=C_{D(v)},\quad S=B^2,\quad A=CB .
\]
The [product proof](ReturnSymMixed.lean#L46) gives, for both \(H=H_+\) and \(H=H_-\),
\[
 H(Sx,y)=H(x,Sy),\qquad H(Ax,y)=-H(x,Ay),\qquad
 AS=SA,\qquad A^2=-S^2 .
\]
In this pair \(S\) is built from the hyperbolic action alone. \(A\) uses both actions.

With \(p=(1,0,0)\), write \([q]_0\) for the first coordinate. For every nonzero \(v\),
\[
 [Sp]_0=h(v,v)\ne0,\qquad [Ap]_0=i[Sp]_0\ne0 .
\]
The [ratio](ReturnSymMixed.lean#L75) recovers the phase \(i\) with \(i^\dagger=-i\), \(i^2=-1\). Among maps satisfying both product identities, [one mixed reading](ReturnSymOrient.lean#L45) at any such direction determines the entire map up to pointwise equality of recovered scalars. Both global orientations are possible before that reading.

## How a symmetric input forces the skew direction

A returning chart means `ReturnsAt K e f o`. Let \(K(x,y,d)\) mean that the comparison of \(x\) with \(y\) has output \(d\). The incidence relation links two rows when their compact comparison is zero. A live anchor has a nonempty incidence row in the sense that isolation leads to a contradiction.

1. At any live anchor \(h\), the [seed construction](ReturnSymSeed.lean#L36) finds a distinct row \(x\) with \(K(x,h,a)\), \(K(h,x,a)\), \(K(h,h,t)\) and linked outputs \(a,t\). All four entries on \(\{h,x\}\) are symmetric. This construction precedes the growth test.
2. A valid finite extension, `cl_larger`, contains the old points and their outputs. It uses a bounding diagonal label and fresh rows to store ordered pairs of old outputs while preserving their probe comparisons. Applied to \(a,t\), this forces entries \(K(z,y,i)\), \(K(y,z,j)\) with \(i,j\) linked. The [forced pair](ReturnSymSeed.lean#L47) satisfies \(i\ne j,\ i^\dagger=j,\ i+j=0,\ ij=1\). Both labels occur in the extension. This excludes a trivial scalar involution.
3. The [history theorem](ReturnSymHistory.lean#L62) provides histories of every finite length and proves that **every** valid history from the seed writes these same two labels, up to order, on a fresh row at every step. The [orientation theorem](ReturnSymOrient.lean#L71) converts each ordered choice into a direction map for the two geometries. Arbitrarily long finite histories are proved without choosing an infinite history.
4. For any one live anchor, [extension on all its symmetric two-point states](ReturnSymGrowth.lean#L53) is equivalent to extension on every nonempty finite state. The [probe condition](ReturnSymStar.lean#L56) only asks that each successful test there also succeed on some pair of reversed outputs. The [scalar reduction](ReturnSymFixed.lean#L63) needs square roots only on fixed inputs. A root of a represented norm must be fixed, and a root of the opposite of the unit must be skew. No live skew row is postulated.

## What the table must reproduce

The [table test](ReturnSymTable.lean#L37) expands into [two definitions](sym-inputs.md). The only atomic propositions in them are entries of \(K\). Write \(K(x,y)\) for the output in the following test.

* Find a constant row \(K(o,x)=e\) and a label \(j=K(h,e)\) with \(K(j,e)=o\).
* For each \(d=K(x,e)=K(e,x)\), find \(a\), write \(s=K(a,e)\), \(t=K(e,a)\) and require both
\[
 K(s,t)=K(d,e),\qquad K(s,s)\in\{K(d,e),K(d,j)\}.
\]

The first comparison uses a reversed pair. The second tests one diagonal in either column. The [coincidence proof](ReturnSymCubePeak.lean#L59) shows that the first column case forces \(s=t\). It compares the two Gram products before cancelling the cubing on fixed values. It does not assume arbitrary complex cubes have unique preimages. The [other column](ReturnSymCube.lean#L75) represents the negative of \(d\) as a norm. The two cases together [recover the thermal response](ReturnSymCubeLaw.lean#L72) with exponents \(3,2\). The zero comparison supplies the phase. [Excluding any finite collection of input rows](ReturnSymCubeOnly.lean#L66), even the unit row, leaves the test equivalent.

The [exact unmarked statement](ReturnSymTable.lean#L52) is
```
cl_datum K ↔ WholeComparison K ∧ sy_table K
```
The two definitions above describe the second conjunct. Whole comparison remains a separate requirement. On a returning chart the second conjunct is equivalent to [all finite extensions](ReturnSymTable.lean#L67). The [counterexample](ReturnSymEntry.lean#L60) satisfies whole comparison, ordinary expansion, both product identities, the decay threshold and every singleton extension, yet fails the table test. Preserving old relations and adding new ones leaves open the justification for storing every ordered comparison in this particular way.

The [binary result](ReturnSymShift.lean#L164) separately proves that, with the shift and chosen paths available, joint non-refutability of the compatibility conditions gives actual witnesses. The [decision proof](ReturnSymShift.lean#L78) decides each incidence in that context. The [equivalence](ReturnSymShift.lean#L201) retains the quiet-row requirement under double negation. It does not replace it by a single witness.

The [recording theorem](ReturnSymEntry.lean#L38) covers the input and the reconstruction and readback rules at every finite depth. Writing a record requires a proof. The [closed example](ReturnSymEntry.lean#L73) provides a model with the growth, operators, response and recording. The general implications remain conditional on their stated inputs. A unique complete complex realization, a physical energy cycle and an absolute length remain open.

## Verification

* The [inventory](sym-inventory.md) contains 45 theorems and nine definitions in 14 new modules. All 54 printed axiom lists are empty. The 52 general results reach 5,343 declarations, including 4,065 proofs. Only the closed example and the counterexample use the concrete models.
* The [dependency report](sym-audit.json) separately tracks the symmetric seed and ratio under `isolated` (2,789 declarations), the product and orientation proofs under `geometric` (2,777) and the thermal argument under `thermal` (2,758). The thermal argument uses the intermediate reading test from [ReturnSymCube](ReturnSymCube.lean#L37). It does not use the ordered product identities or the full growth condition.
* Two elaborations, one in a clean directory with the same parent imports, produced identical [input](sym-input.txt), [log](sym-replay.log) and report. Each replay started with an empty environment at trust level zero and checked 15,196 submitted declarations including 11,275 proofs, plus 250 generated recursors. Each rejected a corrupted proof and checked the recording of the submitted proofs.
* No Mathlib, Drk, opaque declaration, quotient primitive, placeholder, `Classical.choice`, `propext` or `Quot.sound` appears in this proof closure. The checks use Lean's type theory and kernel. The parent archive also contains separate historical material outside this proof closure.
* The [historical inventory](sym-history.json) retains 4,908 of 7,343 statements. The remaining 2,435 include helpers. These new statements receive no credit for a different historical statement.

From this directory, check the saved evidence and hashes with

```sh
python3 -B check_sym.py
```

For a fresh kernel replay on the development installation, run

```sh
ulimit -s 65520
python3 -B replay_sym.py
```

The [parent archive](ReturnNorm.zip) is pinned by SHA-256. The offline check uses the included source and evidence. Fresh elaboration requires Lean 4.29.1 at the location in [lean.sh](lean.sh) and the compiled parent modules in [lean_path.txt](lean_path.txt). Compiled objects are external to the archive.
