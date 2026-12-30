# What happened to the frame and the motions?

A frame chooses how to read the relation from a unit. A motion relates points before and after a change. The [archived definition](MOTION-RECOVERY.md) quantifies over both. The [new theorem](shared/RHSharedDatum.lean#L56) constructs a frame, proves that every frame has the same blank, and proves the required invariance of the marked row. Its input quantifies only over points.

For the [normalized theorem](shared/RHSharedCriterion.lean#L41) start with a symmetric contact relation $Q$ and a point $e$ with $Q(e,e)$. Use $A_k$ and $\equiv_k$ from [equations (4) and (5)](Directions.lean). The comparison $C_a(x,u)$ is the [point path](incidence/RHIncidencePath.lean#L17) from $x$ to $u$ with reference $e$ and parameter $a$.

## How one side determines the other

Take any comparison $C_a$ with at least one output for each input. The [shared contact test](shared/RHSharedTests.lean#L13) says that whenever

$$
Q(x,t),\quad Q(y,t),\quad C_a(x,u),\quad C_a(y,v),
$$

there is some $s$ with

$$
Q(u,s),\qquad Q(v,s),\qquad \forall k,\quad t\in A_k\Longrightarrow s\in A_k.
$$

The witness $s$ can depend on both rows and both outputs. Here is why all such comparisons give one consistent column.

1. Start from one contact with $t$, and apply the test to the same row twice. This supplies $s$. Now pair that row with any other row contacting $t$. The new witness $r$ and $s$ share the first output $u$ as a contact by symmetry. Since $s\in A_t$, also $t\in A_s$, hence $r\in A_s$. Equation (4) gives [equal rows](shared/RHSharedPartner.lean#L28). For a blank take the blank itself. This [constructs the column](shared/RHSharedPartner.lean#L38) without choosing a global function.
2. Require that each $x\in A_e$ is blank or can reach $e$ by [two uses of the same comparison](shared/RHSharedTests.lean#L19) passing the shared test. Returning to the mark fixes every row in both slots of the composite. One preimage of $e$ lets the [inverse proof](shared/RHSharedInverse.lean#L22) reverse the composition.
3. Now [every comparison](shared/RHSharedAxis.lean#L55) passing the shared test has a partner covering all points. This includes comparisons never used to reach $e$. The column relation $D_a$ is exactly

$$
D_a(t,s) \iff \forall x,u,\quad C_a(x,u) \Rightarrow
\bigl(Q(x,t)\iff Q(u,s)\bigr).
$$

The equality is at the level of contact values. There can be multiple names for one row. The column proof uses symmetry, self-contact at $e$ and the two-step requirement, before either local geometric test.

## What else the proof uses

* **Point recognition at the unit.** For $Q(k,e)$ require $x\sim k$ if and only if $x\in A_k$ and $x\equiv_k k$. The [diagonal argument](shared/RHSharedMotion.lean#L20) only uses the implication toward equal rows at a blank $x$. The full law at every $k$ follows.
* **Visibility in the other direction.** At some $f$ with $Q(f,f)$, take $x\in A_f$. If $Q(i,x)$ fails for every $a,i$ with $C_a(e,a)$ and $C_a(f,i)$, then $x$ is blank. This [suffices for blank reflection](shared/RHSharedVisible.lean#L62). The previous test checked visibility in every live direction.
* **Local outputs at that same $f$.** Every point has an output for the [local step](RHLocalUnit.lean#L53) and an output for the [perpendicular comparison](incidence/RHIncidenceTests.lean#L30). For $Q(k,e)$, $a\in A_e$ and $x\equiv_k a$, all step outputs on $x$ agree in direction $k$ with all step outputs on $a$.

From these hypotheses the [motion theorem](shared/RHSharedMotion.lean#L31) proves that the perpendicular comparison itself carries $f$ to $e$, covers all points, preserves and reflects contacts, and has an inverse given by three forward applications. The local step takes a blank to $e$ and reproduces agreement in every direction. [Selection](shared/RHSharedCriterion.lean#L21) then uses this very motion.

The [four-point obstruction](shared/RHSharedFour.lean#L22) uses the subsets of a two-element set with contact defined by nonempty intersection. It passes both unit return tests, has the recovered paired motions, and satisfies full point recognition, visibility and the displacement tests. The blank and the two singleton marks all have perpendicular outputs. The union has none. There is no solution at any mark. Thus simply dropping availability of the perpendicular comparison from this criterion loses the implication to selection.

For the archived presentation the [additional conventions](shared/RHSharedDatum.lean#L21) identify the sign and require distinct names on the reference axis. The [selection and membership theorem](shared/RHSharedClosure.lean#L46) recovers the explicit tables, the archived datum and the frame. Reading the second table [recovers the normalized tests](shared/RHSharedClosure.lean#L21). Membership records a proof. It cannot turn an unproved hypothesis into a theorem.

The [existence theorem](shared/RHSharedClosure.lean#L95) exhibits one model with no free inputs. Deriving the local tests for every instance of the verbal equality principle remains open.

## Verification

The [inventory](verification/shared/inventory.tsv) lists the 23 new theorems, three definitions and three generated pattern matches. Only two new definitions occur in the input. The third, [SharedColumn](shared/RHSharedPartner.lean#L21), describes a relation constructed in the proof.

The [joint replay](verification/shared/totals.json) checked 14,952 declarations, including 11,843 theorem statements, in an empty Lean kernel. The checked dependency closure contains no axiom declaration, admitted proof or Mathlib constant. A theorem with hypotheses still requires those hypotheses. The [manuscript comparison](verification/shared/claims.tsv) has 165 mapped entries and 33 unmapped entries. A mapping records the scope of the internal result.

The [audit](audit/check_shared.py) checks the point formulas and the argument types at the selection entry point. It excludes direct references to the previous paired tests, the new partner and arbitrary transformation variables. This syntax check cannot exclude all equivalent reformulations. The dependency check separately excludes the local step and perpendicular test from the partner proof. It excludes the frame, marked geometry and solution from the motion proof. The partner proof uses 120 declarations and the motion proof uses 455, including dependencies.

Run `python3 -B audit/check_shared.py --inventory` to verify the saved evidence without starting Lean. Omit `--inventory` to repeat the guarded serial replay. Run `python3 -B audit/test_shared.py` for the regression tests.
