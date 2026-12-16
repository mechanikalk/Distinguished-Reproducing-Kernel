# A field witness for the source theorem

**Build one axiom-free field next for the existence result.** Keep the question of why the full physical datum would select the complex realization separate. The existing `Fld` interface permits the identity involution. A witness for the interface alone will not distinguish the complex and real examples.

## What checked

The [original field model](../../../concise-ch2-cp2-claude/verification/work-claude-model/README.md) was rebuilt in a temporary directory using the author's check script with `--mathlib`. The four module sources and proof statements are unchanged. The recheck uses their pinned search paths with the temporary build directory first. The Mathlib comparison is compiled separately and is absent from the empty-kernel replays. The [results](verified.json) include hashes of the input sources.

| Replay | Roots | Submitted declarations | Additional recursors |
| --- | ---: | ---: | ---: |
| `Start` | 1 | 37 | 10 |
| `model_start` | 1 | 234 | 13 |
| All mathematical theorem roots in the four model modules | 126 | 3,298 | 62 |
| Connections to the incidence construction | 2 | 3,834 | 66 |
| Independent canonical code proofs | 5 | 165 | 9 |

Each replay starts with an empty environment, zero imports and trust level zero. [ModelReplay.lean](ModelReplay.lean) rejects axioms, quotient primitives, unsafe declarations and partial declarations reached in the proof terms. The original tactic program is outside the mathematical inventory. [The replay record](replay.json) includes every submitted name. The [code proofs](codes.json) have a separate replay.

* [The 19 definitions of Start](Start.md) include three top-level tests. The field model proves them simultaneously. A name given to a predicate carries no proof of it.
* [ModelGeometry.lean](ModelGeometry.lean) proves that the table read at the terminal incidence stage satisfies the two height tests, is fixed, recovers the chart and passes whole comparison. The second theorem identifies every entry with the compact cubic. These results combine the supplied field model and the [incidence package](../work-native-incidence-height/README.md). Their proofs use the earlier return equivalences.
* The Mathlib witnesses for the complex and real coordinate planes use `propext`, `Classical.choice` and `Quot.sound`. Both work. Thus `Start` and `WholeComparison` permit a model over the reals. Both examples are complete, so comparing just those two leaves the completeness question open.
* Constructing an inhabitant of `Fld` without axioms would remove the field premise from `source_exists`. This is a model existence result. It would not deduce the chosen field from the primitive datum, prove that every source is isomorphic to the complex plane, or derive the kernel rules used to check the proof.

## The first reusable step

[CanonicalCode.lean](CanonicalCode.lean) proves a way of obtaining ordinary Lean equality from numbered expressions. Assume a computable equivalence \(R\) of natural number codes. For code \(n\), search through \(0,\ldots,n\) for the first equivalent code. Reflexivity guarantees success. The least codes of two expressions coincide exactly when they are equivalent. The proof gives a subtype of canonical representatives and shows how to transfer binary operations compatible with \(R\).

This lets a candidate construction use unreduced fractions and cross multiplication internally. At the end, use the least code in a class to obtain ordinary equality. To apply it, one still needs a coding of the expressions, a convention for invalid codes, an executable equivalence test, the three equivalence laws and compatibility of all operations. Bounded search is a simple existence construction and may be slow. The proposition `a = b ∨ a ≠ b` in `Fld.dec` does not supply an executable `Decidable` by itself.

## Two ways to close the norms

The following are proposed constructions. Neither tower is formalized here.

**For the identity involution**, the proposed Pythagorean tower adjoins square roots of \(1+x^2\). It stays algebraic. A square already in the current field has to be recognized before adjoining a root so the extension is a field. A useful test for a nonnegative rational \(n/d\) with \(d>0\) is whether \(nd\) is an integer square. This follows from \(n/d=nd/d^2\) and the integrality of a rational square root of an integer.

**For any witness to the given interface**, there is another option that avoids deciding squares. Begin with the rational field and the identity involution. Maintain the stronger invariant that a finite sum of norms can vanish only if all the arguments vanish. At a stage for an element \(x\), set \(c=1+N(x)\) and adjoin a transcendental \(t\) in a rational function field. Define

\[
t^\dagger=c/t,\qquad N(z)=zz^\dagger.
\]

The invariant makes \(c\) nonzero. Since \(c^\dagger=c\), this operation is involutive and \(N(t)=c\). To preserve the invariant, clear denominators in a vanishing sum of norms by multiplying by the norm of their common denominator. For the resulting polynomials \(p_i=\sum_j a_{ij}t^j\), take the constant Laurent coefficient of \(\sum_i p_i p_i^\dagger\). It gives

\[
\sum_{i,j} c^j N(a_{ij})=0.
\]

Use \(cN(a)=N(a)+N(xa)\) repeatedly. Each original coefficient norm occurs in the resulting sum, so the previous invariant forces every coefficient to vanish. Ordinary polynomial arithmetic suffices by shifting all exponents up by a common degree bound before reading the coefficient. Formalization still needs the fraction laws, preservation of nonzero denominators, the coefficient proof and a schedule covering each expression after its stage of definition.

For \(a\ne0\), schedule \(x=b/a\). The corresponding \(at\) has norm \(N(a)+N(b)\). For \(a=0\), use \(b\). This route trades the square test for polynomial arithmetic and introduces a nonidentity involution. It is useful for existence if that trade is cheaper. It does not produce the intended complex completion.

## Recheck

Run in this directory with the adjacent source copies and Lean 4.29.1 available.

```sh
python3 -B verify_model.py --mathlib
python3 -B check_codes.py
```

