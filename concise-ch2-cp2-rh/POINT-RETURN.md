# What follows from the return equation?

[The earlier package](MOTION-RECOVERY.md) describes a frame explicitly. An intermediate version used three motion conditions in a theorem characterizing solutions. That characterization showed equivalence but by itself gave no derivation of those conditions from the shorter principle. The proof here starts with a binary relation $Q$, at least one positive entry, and an equation that tests return using only points of $Q$. It contains no variables ranging over operations, motions, predicates, fields, or kernels. Its [equivalence to the preceding contact equation](pointlaw/RHPointLawMotion.lean#L18) holds in both directions when there is a positive entry.

The distinction that matters is **which evaluation returns the table**. The identity map preserves every table. The equation below requires that the same contacts be read back after specified projections and paths. Lean does not derive this choice of evaluation from $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ alone.

## Where the three motion claims stand

| Claim | Result in this proof |
| --- | --- |
| Every point admits a unit displacement | [Derived at each unit](pointlaw/RHPointLawMotion.lean#L56) |
| Every point admits a perpendicular output | [Derived at the same unit and transverse reference](pointlaw/RHPointLawMotion.lean#L56) |
| Displacement preserves directional agreement | [Derived on the original tests](pointlaw/RHPointLawMotion.lean#L56), then [proved in both directions on all inputs](pointlaw/RHPointLawMotion.lean#L78) |

The first theorem constructs a unit, the two outputs and the restricted agreement law before invoking a solution or its arithmetic. The stronger theorem identifies displacement with addition by the unit and recovers the inverse of the turn by three further turns. The [point recognition law](pointlaw/RHPointLawSeparation.lean#L43) needs only the equation.

## A concrete test of the gap

Consider the orthogonal coordinate directions $e=(1,0,0,0)$ and $f=(0,1,0,0)$ in the four-coordinate Hermitian example. Put $z=(1,0,1,0)$. A contact means that the Hermitian value is one. Both $e$ and $z$ read as one along $e$ and zero along $f$. In fact all tests along those two directions agree. But at the column $z$ we have

$$
\langle e,z\rangle=1,\qquad \langle z,z\rangle=2 .
$$

[Lean checks](pointlaw/RHPointLawBoundary.lean#L25) that a single joint projection takes $(e,z)$ to $(e,e)$. If the return equation held, the [common-start theorem](pointlaw/RHPointLawReturn.lean#L35) would give identical rows for $z$ and $e$. The column $z$ contradicts this. The proof of the contradiction uses no motion-recovery theorem.

The same example satisfies the boxed point law, has a blank and a unit, preserves the exact Hermitian value under every paired change, and has a four-cycle and a perpendicular motion. This rules out inferring the specified evaluation from that particular conjunction. It leaves open whether a more precise account of evaluation in the original datum supplies the missing restriction.

More generally, let $Q(e,e)$ hold, and let $f$ have a contact but none on $A_e$. [Two directions separate rows](pointlaw/RHPointLawSeparation.lean#L20) under the equation. If $x\equiv_e y$ and $x\equiv_f y$, project $x$ at $e$ to $a$. Then $(x,x)$ and $(x,y)$ both project to $(a,a)$. Their common start forces $x\sim y$. This is a separation theorem. It does not identify the recovered scalar field with an external complete field.

## The exact input

Use [equations (4) and (5)](Directions.lean#L11) for $A_k$ and $\equiv_k$. Write $x\sim y$ for equality of contact rows and call a row blank if it has no contacts. Three abbreviations occur in the [new Lean file](pointlaw/RHPointLawTests.lean#L19).

1. A **joint projection** $(x,y)\to(a,b)$ uses a self-contact $e$, a live $f$ missing $A_e$, and a point $k$ contacting $e$. It requires $x\equiv_f y$, $a,b\in A_e$, $x\equiv_k a$ and $y\equiv_k b$.
2. Write $D_{d,o}(x,y)$ if the following [three projections](pointlaw/RHPointLawTests.lean#L26) exist for some $b,v,a,c$.
   $$
   (d,o)\leftarrow(b,v)\to(a,c)\leftarrow(x,y).
   $$
   Say that $D_{d,o}$ is stable when every joint projection $(i,j)\to(b,c)$ gives $D_{d,o}(i,j)\iff D_{d,o}(b,c)$. This tests a specific relation on points. It replaces the universal quantifier over binary predicates.
3. Write $P_p(x,i)$ for the [contact path](incidence/RHIncidencePath.lean#L17) from $x$ to $i$ based at $(e,p)$. It preserves all direction memberships and uses two shared tests, with blanks corresponding to blanks. A pair $p,q$ [returns](incidence/RHIncidenceTests.lean#L12) if $P_p,P_q$ cover all inputs and outputs and preserve and reflect every contact together. Write $[x,y]_e=[u,v]_e$ if, for every such pair and every $P_p(x,i),P_p(u,j)$, the answers $Q(i,y)$ and $Q(j,v)$ coincide. This is [ReturnMatch](pointlaw/RHPointLawTests.lean#L31).

With this notation the [full equation](pointlaw/RHPointLawForward.lean#L20) requires, for every $r,k,t,x$, that $Q(k,t)$ hold **if and only if** there exist $o,d,z,a,u,e,p,q$ with all the following properties.

* $o$ is blank, $D_{d,o}$ is stable, $D_{d,o}(r,k)$ and $D_{d,o}(r,z)$ hold, and $Q(t,z)$ holds.
* Every direction containing $z$ contains $a$.
* The pair $p,q$ returns at $e$. Either $a$ is blank or some $P_p(z,i)$ has $Q(i,x)$.
* For every returning pair $b,c$ at $e$, if $y\in A_z$, $P_b(y,i)$ and $P_c(x,j)$, then $[i,j]_e=[y,a]_e$.
* For every $v$, if $[u,z]_e=[z,v]_e$, then $[v,u]_e=[z,a]_e$.

The reference $e$ in the path tests is a bound variable. It need not be the unit ultimately recovered. The additional requirement $\exists x,y\, Q(x,y)$ excludes the empty relation. The equation alone allows it. Counting the entire right side as one formula does not eliminate the conditions inside it.

## What the proof removes

* **Reachability of the reported point.** The positive test concerns the original input $x$. It does not ask for a change sending $z$ to $a$. [Two applications](pointlaw/RHPointLawDetection.lean#L61) recover reachability on a live direction. A first image $i$ contacts $x$, a second image $j$ contacts $i$, and the common contact identifies the rows of $j$ and $x$. The proof also handles a blank report and repeated names.
* **Quantification over paired changes.** A single path return gives [coverage](pointlaw/RHPointLawPaths.lean#L19). At any covered reference, [the path comparison](pointlaw/RHPointLawPaths.lean#L35) recovers comparison under all paired changes.
* **Quantification over invariant predicates.** Stability under a single projection lets the finite formula travel along any [earlier link](pointlaw/RHPointLawTests.lean#L44). In the converse direction, [three projections suffice](pointlaw/RHPointLawBound.lean#L42) because the recovered addition constructs the intermediate pair. The forward proof of the motion inputs does not need that construction.

The [criterion](pointlaw/RHPointLawMotion.lean#L39) is equivalent to existence of a normalized solution on the given relation. [An explicit model exists without premises](pointlaw/RHPointLawSelection.lean#L91). Given the criterion, [one cubic selects both graphs at each unit](pointlaw/RHPointLawSelection.lean#L40). [Both graphs are recovered by point formulas](pointlaw/RHPointLawClosure.lean#L21) from either face, and $D_{a,o}(y,x)$ computes $a+x=y$ for any blank $o$. The [membership proof](pointlaw/RHPointLawSelection.lean#L18) uses an established solution to record the criterion. That implication is distinct from deriving it for an arbitrary state.

## Verification

[The inventory](verification/pointlaw/inventory.tsv) contains 33 new theorems, three mathematical definitions and two generated pattern matches. The axiom lists of all new declarations are empty. [The replay](verification/pointlaw/totals.json) checked 16,110 declarations with 89 generated recursors and 12,889 theorem statements. The checker rejected a corrupted existence proof and a changed inventory translation.

[The input audit](verification/pointlaw/criterion.tsv) expands the same equation through ten mathematical definitions, including the three abbreviations above. [The dependency checks](audit/check_pointlaw.py) distinguish the forward proof, the converse and the existence model. The development retains Lean's logic and kernel. A conditional proof with an empty axiom list still has the hypotheses shown in its statement.

[The independent tests](audit/test_pointlaw_examples.py) compare the two equations on all 531 binary tables of size at most three. Only all-blank tables pass at those sizes, so none provides the required positive entry. The tests also check 500 exact rational examples of the three projections and the four-coordinate discrepancy. The [manuscript inventory](verification/pointlaw/claims.tsv) remains unchanged. It links 187 of 198 assertions, including partial results and corrections. Eleven still lack a link.

To check the saved evidence without invoking Lean, run these commands at the package root.

~~~sh
python3 -B audit/check_pointlaw.py --inventory
python3 -B audit/test_pointlaw.py
python3 -B audit/test_pointlaw_examples.py
~~~

The separate [syntax check](audit/PointLawSyntax.lean.inc) inspects all ten compiled definitions, the right side of the criterion and five forward inputs. It rejects the older comparison and pair link as negative controls. With the matching Lean toolchain available, the following commands replay the package and then run the [guarded syntax check](audit/check_pointlaw_syntax.py). They run one Lean process at a time.

~~~sh
python3 -B audit/check_pointlaw.py
python3 -B audit/check_pointlaw_syntax.py
~~~
