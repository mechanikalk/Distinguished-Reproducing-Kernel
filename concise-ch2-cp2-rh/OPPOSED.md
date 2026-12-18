# Reading the two sides in opposite directions

**A single contact test now recovers both the detection of a reading and agreement under changed names.** It works at every returning row. The [equivalence](opposed/RHOpposed.lean#L303) holds for the same relation, including the empty relation. Together with the [December 17 comparison](checkpoint/RHCheckpoint.lean#L61), it leaves the selected solutions unchanged at each unit.

## The equation in English

Start with a table of yes or no answers $Q$. A **blank** has no positive answers. To test a contact at $(k,t)$, use any point $x$.

1. Link $(x,k)$ to a pair $(d,o)$ ending at a blank. Link that pair back to $(x,z)$. Read the original contact in reverse at $(t,z)$.
2. In direction $z$, the probe $x$ either agrees with the blank or admits the following test. Find one paired change $(H,G)$. For **every** paired relabelling of $(z,x)$ to $(i,j)$, read $i$ forwards through $H$ and $j$ backwards through $G$. Every resulting pair must be in contact.

The original entry has to be positive exactly when this procedure can return a positive answer. It must work for every probe, with the same contact table throughout.

Write $\simeq$ for a link, $\equiv_z$ for agreement in direction $z$ and $\mathcal P$ for the paired changes. [The Lean input](opposed/RHOpposed.lean#L30) is

$$
\begin{aligned}
Q(k,t)\quad\Longleftrightarrow\quad
 &\exists o,d,z,\quad o\text{ blank},\quad
 (x,k)\simeq(d,o)\simeq(x,z),\quad Q(t,z),\\
 &\qquad x\equiv_z o\quad\text{or}\quad
 \exists(H,G)\in\mathcal P,\quad\forall(A,B)\in\mathcal P,\quad\forall i,j,u,v,\\
 &\qquad\qquad A(z,i)\land B(x,j)\land H(i,u)\land G(v,j)
 \ \Longrightarrow\ Q(u,v).
\end{aligned}
$$

The last alternative applies to the directional reading. Both alternatives require the blank, links and reversed contact. All four changes in the formula are relations, so repeated names cause no ambiguity.

### What the notation requires

* [Direction and agreement](Directions.lean#L11) are (4) and (5). A point belongs to $A_z$ when its row equals that of $z$ or the rows have no positive column in common. Agreement on $A_z$ compares all columns there.
* A [paired change](RHRepeatReading.lean#L15) consists of two relations. Each covers its inputs and outputs and keeps points on their directions. Acting together, the two relations preserve and reflect all contacts. The uniformity requirement is substantive. One pair must work for every relabelling of the specified cell.
* A [link](recenter/RHRecenterLink.lean#L21) means agreement on all predicates on ordered pairs that are invariant under [joint projection](pointlaw/RHPointLawTests.lean#L19). A joint projection uses a self-contacting reference $e$, a live row $f$ silent on $A_e$, and a row contacting $e$. Project the two inputs onto $A_e$ using that last row, provided they agree in direction $f$. Self-contact still occurs inside the link definition. The additional case split at the returned row has disappeared.

The [dependency inventory](verification/opposed/criterion.tsv) expands the input to seven existing definitions. The previous [comparison of whole readings](RHRepeatReading.lean#L19) is now a consequence. The proof introduces no new mathematical definitions.

## How two steps arise

Take a pair $(H,G)$ in the test. Suppose $H(i,u)$, $H(u,b)$ and $G(v,j)$. Preservation and reflection applied to $(u,v)$ give

$$
Q(u,v)\quad\Longleftrightarrow\quad Q(b,j).
$$

The [two-step theorem](opposed/RHOpposed.lean#L18) uses coverage of both relations to prove this for all outputs in both directions. The single forward and backward comparison therefore tests the same first change twice. There is no need to give a square root operation in advance.

At a unit $k$, a successful test transports a contact through every relabelling. This [fixes the action on other images](opposed/RHOpposed.lean#L92) once its effect on $k$ is known. Applying that fact in the two possible orders proves [exchange](opposed/RHOpposed.lean#L108) and hence [agreement of all readings](opposed/RHOpposed.lean#L121). The silent case uses the joint projections. An aligned point silent on its own reference direction [must be blank](opposed/RHOpposed.lean#L133), since projecting the repeated pair to the point and a blank forces their rows to agree. These arguments give the [earlier criterion](opposed/RHOpposed.lean#L219) without invoking a selected solution.

**What can vary?** Once the equation holds, [a single successful comparison](opposed/RHOpposed.lean#L436) suffices to certify a proposed pair at every relabelling of the cell. [Any two successful choices](opposed/RHOpposed.lean#L459) have the same two-step effect on every row in the entire table. The intermediate points can still differ. Using the single comparison as an initial hypothesis would reverse the dependency.

## What is proved

* One positive entry and the equation give [a unit, a displacement and a perpendicular output at every point, and preservation of the required directional agreements](opposed/RHOpposed.lean#L317). The proof obtains these before using selection. The full two-way agreement theorem follows via [the earlier proof](axisread/RHAxisReadMotion.lean#L56).
* At each unit [the same cubic $a=b(1+z)^3$ fixes both graphs](opposed/RHOpposed.lean#L344). The theorem reconstructs the input equation from these graphs and records it with the rule for membership. The degree comparison is with the specified power family.
* [Either graph alone](opposed/RHOpposed.lean#L383) recovers the normalized table, both graphs, the unit row and the new equation.
* [Contact by contact](opposed/RHOpposed.lean#L333), the equation also describes the empty case. [A nonempty example](opposed/RHOpposed.lean#L399) exists without hypotheses. Existence of an example does not exclude a different empty table.

## The remaining foundational question

Equality specifies which answers must agree. We still need a reason why evaluation of the whole state requires the links and the uniform forward and backward comparison. [The four-point proof](checkpoint/RHCheckpoint.lean#L84) excludes deriving all three motion requirements merely from the boxed point law and its iteration. The [four-coordinate proof](axisread/RHAxisReadBoundary.lean#L58) shows a collision in a joint projection even with a four-cycle and exact preservation of Hermitian readings.

[The real-plane calculation](opposed/REAL-PLANE.md) isolates the other issue. The links and reversal work there, while crossing at the negative unit would require a scalar with square $-1$. This is a mathematical argument outside Lean. It illustrates why both parts of the equation have content.

## Checks

The [replay](verification/opposed/replay.txt) covers the prior library, the four checkpoint proofs and the 22 new proofs. All 26 additional theorem axiom lists are empty. The empty kernel checked 16,254 declarations plus 89 generated recursors, rejected a corrupted existence proof and checked 13,019 complete statement recordings. The [inventory](verification/opposed/inventory.tsv) and [full statements](verification/opposed/statements.tsv) show the hypotheses. Anonymous proof arguments include implications inside a universally quantified result. The [manuscript inventory](verification/axisread/claims.tsv) remains at 191 of 198 assertions linked to work, including partial results.

Run the saved checks from the extracted package root without starting Lean.

~~~sh
python3 -B audit/check_axisread.py --inventory
python3 -B opposed/check_evidence.py
python3 -B opposed/test_evidence.py
python3 -B opposed/test_opposed.py
~~~

For a fresh replay, run the following commands in sequence. The first command builds the earlier modules. The second uses the same one-worker guard with a 9,536 MiB limit.

~~~sh
python3 -B audit/check_axisread.py
python3 -B opposed/replay_opposed.py
python3 -B opposed/check_evidence.py --compare
~~~
