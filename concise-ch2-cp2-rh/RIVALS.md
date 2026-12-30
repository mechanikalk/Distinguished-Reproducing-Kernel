# Kernel selection by agreement of area comparisons

[Start with the formal datum](RHRivalUniform.lean#L86) on a relation $Q$. Normalize the sign using the [existing contact formulas](CONTACT-AREA.md). Write $R=\operatorname{ContactLevel}(Q)$ and let $C$ denote the resulting action on points. The proof supplies points $e,f$ with the following properties.

* $R(e,e)$ holds. The contact product at $(e,e)$ returns every input unchanged.
* The area comparison on $e,f$ tested against $e,f$ returns every input unchanged.
* Every column has an image.
* At the single cell $(e,e)$, with input $e$, one output satisfies **all** area comparisons, including those with zero initial area.

These are conclusions. The definition of the formal datum and the five contact formulas are unchanged. The two new scalar expressions in [RHRivalPivot](RHRivalPivot.lean) are used to analyze these conclusions.

## What is selected

For any scalar table $W$ over the project's field interface, consider what it means for $W$ to read the sum and product on $R$. If the sum of $x,y$ returns $z$, then $W(z,k)=W(x,k)+W(y,k)$ for each $k$. If the contact product of $x,y$ on input $p$ returns $z$, then $W(z,k)=W(x,y)W(p,k)$. The [interpretation proof](RHRivalInterpret.lean#L27) derives the effect on columns and oriented areas from just these two rules.

Every such reading is identically zero or has rank exactly two. In either case the output satisfies

$$
 C(x,y,p,z)\quad\Longrightarrow\quad W(z,k)=(1+W(x,y))^3W(p,k)
$$

for every probe $k$. The [dimension proof](RHRivalUniform.lean#L28) uses simultaneous agreement at the single unit cell. The [output proof](RHRivalUniform.lean#L57) then uses agreement with the reference comparison at the cell being read. No list of families or candidate exponents is used.

The [internal model](RHRivalModel.lean#L68) realizes the two rules with the nonzero Hermitian pairing $h$ on the project's constructed complex plane. In that model the readings separate points. Put $r=h(x,y)$ and take $e=(1,0)$. The [closed theorem](RHRivalClosure.lean#L60) proves existence and characterizes every solution at that unit. Its two outputs satisfy

$$
 a=(1+r)^3e,\qquad
 \begin{cases}
 e=(1-r)^3 b & r\ne1,\\
 b=0 & r=1.
 \end{cases}
$$

The first reading evaluates the common equation $a=(1+r)^3 b$ at input $e$. The second changes $r$ to $-r$ and fixes the output at $e$. At the pole the reverse equation has no solution, and the [return rule](RHRivalFaces.lean#L58) emits the blank. The theorem also records the entire characterization in the solution by the previously proved membership law.

## Why one contact detects the dimension

Write $W_{uk}=W(u,k)$ and put

$$
\begin{aligned}
 M_W(u,v;k,l)&=W_{uk}W_{vl}-W_{ul}W_{vk},\\
 D_{xy}(u,k)&=(1+W_{xy})(W_{uk}+W_{uy}W_{xk}).
\end{aligned}
$$

The [scalar proof](RHRivalWitness.lean#L80) works for arbitrary tables. Suppose some minor is nonzero and $W_{eo}=1$. The contact can be off the diagonal. A [second row and column](RHRivalPivot.lean#L36) exist with $\Delta=M_W(e,f;o,g)\ne0$. If all tests give the same multiplier $\rho$ at $(e,o)$, then

$$
 M_{D_{eo}}(u,v;k,l)=\rho\,M_W(u,v;k,l).
$$

At $(e,f;o,g)$ this forces $\rho=8$. Write $N_{uk}=W_{uk}-W_{uo}W_{ek}$. On the tests $(u,f;k,g)$ the [same equality](RHRivalPivot.lean#L67) reduces to

$$
 \Delta N_{uk}=N_{ug}N_{fk}.
$$

Thus $W_{uk}=W_{uo}W_{ek}+(N_{ug}/\Delta)N_{fk}$. This reconstructs every entry from two rows and columns. The nonzero minor rules out rank one. Conversely, expansion of any table with two such terms gives $M_{D_{xy}}=(1+W_{xy})^3M_W$ at every cell.

There is a shorter [uniqueness argument](RHRivalWitness.lean#L70) for the exponent alone. Whenever any nonzero minor exists, [some nonzero test](RHRivalWitness.lean#L45) gives the cubic at each cell. Therefore agreement on the initially nonzero tests already fixes the multiplier. The dimension proof also uses the initially zero tests.

## What exact return alone permits

The return tested here is the [contact readback](CONTACT-AREA.md). Read the cells independent of the input point as $A_Q$, read their opposite columns as $B_Q$, and choose between them using the diagonal. These two examples test the logical strength of that particular map.

* **Four coordinates.** [Both readings reproduce](RHRivalClosure.lean#L23), give the same action and satisfy $B_Q\equiv Q$. The original relation recognizes points and has a four-cycle. Every input has at least one answer, and every answer scales that input. Yet at the unit cell, with input $e$, [two outputs have distinct rows](RHRivalConflict.lean#L40). A comparison including the unit gives $8e$. Two perpendicular directions that both miss it give $4e$. The equality of the returned contact tables loses this distinction. The formal datum excludes the example.
* **Split plane.** [The bilinear table](RHRivalSplit.lean#L105) returns exactly, has two distinct decoded readings and gives a unique output point at every input. A live isotropic direction still fails point recognition. The result concerns return of the input relation. It does not assert simultaneous return of both readings for this example.

The examples rule out particular reductions. Whether the simpler requirements taken together imply the full datum remains open. The uniform result describes every scalar reading that respects the operations. It does not give an external field identification, construct a scalar field for every possible relation, or prove that all point types have a single realization.

## Checks and dependencies

The [audit](audit/check_rival.py) checks 68 theorems and two definitions across 17 modules. Its [inventory](verification/rival/inventory.tsv) lists the proposition inputs and direct local dependencies. The [totals](verification/rival/totals.json) include the replay controls and dependency groups. The kernel replay checked 7,311 declarations and 5,630 whole theorem statements. It rejected two deliberately corrupted proofs. No Mathlib imports or Lean axioms occur in the replayed proofs.

The scalar argument and the transfer from readings of addition and multiplication to area comparisons use no marked frame or earlier cubic theorem. The application to the formal datum uses the [previous contact theorem](RHBareFormula.lean#L24) for agreement, whose proof uses the recovered frame and cubic computation. The local criterion explains the force of agreement independently. Its application is not a new proof of agreement from the short point law.

Run `python3 -B audit/check_rival.py --inventory` to inspect the saved evidence without starting Lean. Run `python3 -B audit/check_rival.py` to recheck under the serial memory guard.
