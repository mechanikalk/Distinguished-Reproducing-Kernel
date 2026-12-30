# Which distinctions survive a measurement?

The [main theorem](SightReturn.lean#L74) separates a reversible operation from a strict loss of information. Doubling a point has an inverse up to equality of rows. If we keep only the two labels of one cell, we cannot always tell what either doubling **or halving** its first input would have returned. Keeping the original labels together with the doubled labels recovers the entire scalar pairing row.

The starting point is the [locked input of polar_select](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e`. It requires one positive entry and the two return equalities on a binary relation. The conclusions hold at every admissible unit. All the labels, probes and witnesses at that unit belong to the same solution. The only equality required of scalar representatives is agreement on every contact.

## A strict implication about information

Fix the two tables and a unit. Write $F(x,y)$ for the two readings, $a$ for the scalar pairing of $x,y$, and $A$ for a predicate of scalar names. Readability requires one predicate of the visible labels that gives exactly the truth value of $A(a)$ for **every** realization of those labels. It makes no demand that the predicate be decidable. [The definitions](SightFacts.lean#L18) distinguish three questions.

| Question | Lean predicate |
| --- | --- |
| Does the truth value depend only on the scalar row, independently of the name? | `ScalarFact` |
| Can it be read from $F(x,y)$ alone? | `SingleFact` |
| Can it be read from $F(x,y)$ and $F(2x,y)$ together? | `DoubleFact` |

[Two observations](SightFacts.lean#L55) suffice for exactly the scalar facts. Every scalar row is observable against the unit. For a given report, the proof tests whether there exists a compatible realization satisfying $A$. Repeated names cause no difficulty because all compatible pairings give the same row.

[One observation](SightFacts.lean#L79) has a sharp additional restriction. There are two distinct pairing rows $a_+,a_-$, constructed once and shared by **all** predicates, such that

$$
\begin{aligned}
\operatorname{DoubleFact}(A)&\iff\operatorname{ScalarFact}(A),\\
\operatorname{SingleFact}(A)&\iff\operatorname{DoubleFact}(A)
        \land\big(A(a_+)\leftrightarrow A(a_-)\big).
\end{aligned}
$$

The [witness of strictness](SightLoss.lean#L101) is the predicate “has the same row as $a_+$.” The proof supplies a reader for it at two scales and rules out any reader at one. Thus forgetting the second observation loses precisely the ability to separate the two exceptional rows. Knowledge of the pairing still need not identify both original input points.

## Constructing the exceptional pair

The [earlier question](../joint-reflection/EXCEPTION.md) was whether the collision occurs on every selected pair of tables. [The construction](SightCollision.lean#L20) starts with the two roots $u,v$ of $X^2-X+1$ supplied by the recovered geometry. They are adjoints, $u+v=uv=1$, and $u^3=v^3=-1$. Put $a_+=u-v$ and $a_-=v-u$. Then

$$
1+a_+=2u,\qquad 1+a_-=2v,\qquad
(1+a_+)^3=(1+a_-)^3=-8 .
$$

[Both faces](SightCollision.lean#L61) return the actual common labels at $(d,d^*)$ and $(d^*,d)$, with $d^2=a_+$. They satisfy $K=-8$ and $KL=1$, so the second value is a genuine reciprocal. The two pairings sum to zero and multiply to three. In ordinary complex notation they are $\pm i\sqrt3$. No orientation needs to be preferred.

The earlier ambiguity theorem forces any two different pairings with a common report to be opposite and have product three. [The square comparison](SightFacts.lean#L36) then identifies them with these same two rows in one order or the other. [Equality of cells](SightScale.lean#L52) covers **all** output names, including the blank convention at a pole.

[Centering](SightLoss.lean#L21) constructs $s$ with $2s-1=d$ and proves $s+s^*\ne1$. This is an algebraic witness. It makes no assertion about zeta zeros or the analytic strip.

## The cubic in the two readings

Let $A=(1+z)^3$ be the compact reading and $B=(1-z)^3$ the denominator of its partner. Working with the denominator also covers the blank convention at $B=0$. Use the product of the two shifted inputs and the symmetric and antisymmetric parts of their cubes.

$$
X=(1+z)(1-z),\qquad Y=\frac{A+B}{2},\qquad D=\frac{A-B}{2}.
$$

[The cubic identity](SightCubic.lean#L86) follows for every cell of the selected tables. Since $AB=X^3$ and $A=Y+D$, $B=Y-D$, we get

$$
Y^2=X^3+b,\qquad b=D^2.
$$

[The proof](SightCubic.lean#L45) constructs the midpoint and proves $b=0$ exactly when $A=B$. The [equal-cubes theorem](SightLoss.lean#L50) classifies all such inputs using the same exceptional rows as the information theorem. The origin has $X=1$, $Y=1$. On the two exceptional rows, $X=1+3=4$ and $Y=-8$. In particular $B=-8$ is nonzero there. The table loses the distinction at a finite value. The rational expression $1/B$ has its pole at $z=1$.

### Reading the geometry in ordinary complex coordinates

The following coordinate interpretation is separate from the Lean statements. The parameter $b$ above varies with the reading. Expanding gives $X=1-z^2$, $Y=1+3z^2$ and $D=z(z^2+3)$. The point $(4,-8)$ lies on the $b=0$ cubic $Y^2=X^3$. Its cusp is at $(0,0)$, away from our point.

We can see exactly where the branches meet by retaining both observations. Set $U=(Y-1)/3=z^2$. The pair $(U,D)$ is an invertible affine change of $(A,B)$ and satisfies

$$
D^2=U(U+3)^2.
$$

Off $U=-3$, division gives $z=D/(U+3)$. At $U=-3$ both signs of $z$ give $D=0$. With $T=U+3$ the equation is $D^2+3T^2=T^3$, with distinct tangent lines $D=\pm i\sqrt3\,T$. This point is a node of the joint image. At $U=0$ the only input is $z=0$.

There is also a direct way to compare a **fixed** cubic with the exceptional value. Put $W=1+z$. The condition $A=-8$ gives the $V=0$ points on $V^2=W^3+8$, since

$$
W^3+8=(W+2)\big((W-1)^2+3\big).
$$

The partner separates the third root $W=-2$ because it gives $1/64$. The other two roots $1\pm i\sqrt3$ both give $-1/8$. The points on this smooth cubic are distinct. Their coincidence occurs in the joint readings. On $V^2=W^3+2$, the real point at $V=0$ instead needs $W=-\sqrt[3]{2}$. This comparison alone supplies no such root in the original scalar domain.

## Where the information goes

The [scale proof](SightScale.lean#L26) constructs an inverse to doubling using multiplication by the inverse of the doubled unit. It proves totality in both directions and preservation and reflection of row equality on the whole plane. Doubling the first input doubles its pairing. Two different pairing rows could agree on both faces at one scale only if their product were three. At the doubled scale the product would then be twelve. The [two-scale equivalence](SightScale.lean#L77) proves both directions, and [linearity](SightScale.lean#L95) handles the halved scale.

One can check this distinction directly in the complex coordinates above. On $z^2=-3$, substituting $z^3=-3z$ gives

$$
(1+2z)^3=-35-18z,\qquad (1+z/2)^3=-\tfrac54+\tfrac98 z.
$$

The sign of $z$ changes both answers. The original compact value $-8$ and partner $-1/8$ carry no record of that sign.

The same witness defeats [a predictor](SightScale.lean#L20) in both directions. A predictor may be an arbitrary relation on output labels, but must give exactly the new cell for every realization of the old labels. A list containing all possible future answers across different realizations would be a different task. A second measurement requires access to the original inputs or equivalent information. It cannot be synthesized from the old labels alone.

The [contact proof](SightViews.lean#L40) gives an independent example. At each unit $e$ a live transverse unit $f$ agrees with a blank $o$ in direction $e$, even across all tables with the same views. Yet $Q(f,f)$ holds and $Q(o,f)$ fails. The directions $e,f$ together separate all rows. The selected local step preserves and reflects equality of rows. Each same-view table has an inverse for whole-row composition. If a correspondence covers every input and preserves and reflects all contacts, two distinguishable source rows must have distinguishable images. The target may have additional rows.

[Either entire face](SightReturn.lean#L33) recovers the original contact relation entry by entry after normalizing its links. It restores both tables at the same unit and the two return equalities. This is a statement about full tables, separate from identification at one cell.

## Scope and verification

[Selection](SightReturn.lean#L74) supplies the unit and solution. [The solution proof](SightReturn.lean#L60) extracts the marked arithmetic and the two actual table formulas through `rax_solution_iff` and `au_criterion`. The recording rule is applied only after proving the conjunction. [The closed instance](SightModel.lean#L19) obtains the same datum via `polar_closed` and `polar_recover`, then invokes the public theorem.

What is forced here is a strict ordering of the information available under specified observations. No physical dynamics or rule requiring the system to discard one observation was supplied or derived. An intrinsic arrow would require a distinguished transition and a proof that it loses distinctions even with the full retained data, or a different precise asymmetry. A reversible transition with an incomplete observation already accounts for this example. A claim about unitarity would additionally need a state space, inner product and evolution.

The proofs use Lean's propositions, including predicate quantification, implication, equivalence and existence. They do not derive those logical rules from the datum. The [foundation inventory](../verification/observability/summary.json) tracks inherited rules and direct users. Eliminating Lean's logic and constructing an independent checker remain open. The general argument is isolated from the concrete field model. Only the closed witness uses the latter's natural-number-indexed tower.

From the RH directory, with the [prepared base](../polarization/README.md#verification), run

```sh
python3 -B observability/check_sight.py --replay
python3 -B observability/check_sight.py --inventory
python3 -B observability/test_sight.py
```

The checker follows the local number theory audit. It verifies cached suppliers and the predecessor proof data, applies the existing direct-cycle patch only in a temporary directory, and uses the shared single-process guard with a 9,536 MiB ceiling. It replays the transitive proof closure in an initially empty kernel, checks the binder domains of both public inputs against the locked selection, and verifies that the general proof adds no host declarations or new project primitives. The saved ledger is [kernel.json.gz](../verification/observability/kernel.json.gz). The negative controls edit only in-memory copies.
