# What survives projection?

[Equation (4)](Directions.lean#L11) gives the direction $A_k$ of each point $k$. [Equation (5)](Directions.lean#L14) says when two points agree on every test in that direction. Write $x\sim y$ when they agree on the entire row.

The [previous return test](LOCAL.md) reconstructed which points belong to each direction. We can also ask whether a **contact** survives. Evaluate $x$ on the direction of $k$, then compare the result with $k$ itself.

$$
\boxed{
Q(x,k)\quad\Longleftrightarrow\quad
\exists a\in A_k,\quad x\equiv_k a\ \land\ Q(a,k).
}
\tag{6}
$$

The right side defines the proposed evaluation of a contact using just (4), (5) and $Q$. Equality here is agreement about each individual contact, with no change of unit. Equation (6) is a proposed application of the primitive principle. The proof below tests its force.

The reverse implication always holds. Since $k$ belongs to $A_k$, agreement in that direction includes the test at $k$. For the forward implication, [it suffices to find a representative](RHSelfProjection.lean#L23) on $A_k$ for each successful contact. The other tests in the direction matter. Merely calling $k$ its own representative would lose their answers.

## Recovering a point

For a symmetric contact relation, [equation (6) implies](RHSelfProjection.lean#L33)

$$
\boxed{x\sim k \quad\Longleftrightarrow\quad
  x\in A_k\ \land\ x\equiv_k k.}
\tag{7}
$$

To see why, suppose $x$ passes both tests on the right. By (4), either the rows already agree or there is no common contact. In the second case, any contact with $k$ would, by (6) and symmetry, produce a contact of $k$ inside $A_k$. Agreement would give $x$ that same contact, a contradiction. Thus $k$ has a blank row. Its direction then contains every point, so agreement there is agreement everywhere.

[With a blank row present](RHSelfDirection.lean#L24), (7) has a short equivalent formulation. A point that looks blank in its own direction is blank everywhere.

## What the proof uses

The [exact Lean equivalence](RHSelfProjection.lean#L78) concerns a relation $Q$ at a reference $e$ on the self-contacting face. The following tests are held fixed while (6) is varied.

1. **Opposite readings.** Each comparison has a pair of reports read in opposite orders from a single cell. Comparing those reports reproduces every matching reference name. The reference answer recovers contact in the reverse order. The [raw reading](RHReadingRaw.lean#L18) uses the paired changes of names defined in [the comparison test](RHRepeatReading.lean#L15). [The proof](RHSelfReturn.lean#L42) derives symmetry, $Q(e,e)$ and availability of a reading at every cell. The old separate existence clause is redundant here.
2. **Common contacts.** If the [direction reconstructed from agreement](RHCalibrationDirection.lean#L21) excludes $x$ from $A_k$, a common contact of $k$ and $x$ must be exhibited. A proof that its absence is impossible need not give such a witness constructively. [This test supplies the crossings](RHSelfCrossing.lean#L45) and [the solution supplies the test](RHSelfCrossing.lean#L68).
3. **Perpendicular motion.** There is a total, onto change preserving and reflecting the contact table. The image of each point has no contact with any point whose direction contains the original point. The change sends a transverse reference $f$ to $e$.
4. **Consistency of the local construction.** Compare a point with a representative on $A_e$. If they agree in a direction contacting $e$, every pair of outputs of the [same local construction](RHLocalUnit.lean#L53) must agree there as well. The [construction](RHLocalAnchor.lean#L23) uses contacts and direction readings to specify its possible outputs. Neither a global translation nor its uniqueness is given.

**With these tests fixed**, (6), (7) and the existence of the earlier pair of solution tables at the self-contacting mark are equivalent. The [point criterion](RHSelfCriterion.lean#L48) and [projection criterion](RHSelfProjection.lean#L78) prove both directions. Every point then has a [representative on every direction](RHSelfProjection.lean#L49). [Any two such representatives agree as rows](RHSelfCriterion.lean#L70). Different names for one row are allowed.

The proof has yet to derive the four tests from the short principle alone. They are listed here so that the simplicity of (6) does not obscure the scope of the theorem.

## Where the four-cycle comes from

The forward proof first [rules out all paired changes fixing the unit](RHSelfMotion.lean#L23). Otherwise a common contact of the two references would look blank in its own direction while still contacting the unit. This would violate (7).

The [fibre argument](RHSelfMotion.lean#L83) identifies the points agreeing with the unit in the transverse direction. They lie in the unit's direction. Together with actual crossings and local consistency, this [gives a reversible step and separation by two directions](RHSelfRecovery.lean#L22). A blank diagonal at a point contacting the unit would now make the point indistinguishable from a blank on its own direction. Equation (7) excludes that possibility. The [four-cycle follows](RHSelfRecovery.lean#L47), and the [placement argument](RHSelfRecovery.lean#L72) recovers the earlier geometric tests.

## Two independent checks

| Test | Constructed solution | Bilinear plane | Four coordinates |
| --- | --- | --- | --- |
| Reconstruct (4) from (5) | Yes | Yes | Yes |
| Opposite readings and common contacts | Yes | Yes | Yes |
| Perpendicular motion | Yes | Yes | Yes |
| Preserve each contact under (6) | Yes | **No** | Yes |
| Consistent local outputs for a suitable perpendicular motion | Yes | Yes | **No** |

**Bilinear plane.** In the internal scalar model take $Q(x,y)$ to mean $x_1y_1+x_2y_2=1$. For $e=(1,0)$ and $k=(1,i)$ with $i^2=-1$, $Q(e,k)$ holds. Every point in $A_k$ is a scalar multiple of $k$, and its comparison with $k$ gives a multiple of $1+i^2=0$. [The contact disappears](RHSelfClosure.lean#L130). [The other tests pass](RHSelfReflection.lean#L86). This isolates the difference between recovering directions and recovering each comparison.

**Four coordinates.** The [four-coordinate example](RHSelfFour.lean#L81) satisfies (6), (7) and a genuine four-cycle. At the blank the construction permits both $e_1$ and $z=e_1+e_3$. The test at $z$ contacts $e_1$ but has value $2$ against itself. [The two reports disagree](RHSelfFour.lean#L109). The proof excludes every choice of perpendicular motion for the required consistency test.

## What is recorded

The [joint proof](RHSelfClosure.lean#L56) recovers both faces, the four-cycle, the projection and all of the displayed input tests on the same pair of tables. The reverse implication reads the saved contact equation. A [closed example](RHSelfClosure.lean#L93) records these facts, the original named geometric input, and the rule for recording any consequence proved from it. This establishes existence and recovery in that example. It does not turn an arbitrary assumption into a proof.

The new extension has **40 theorems and no new definitions**. The [saved replay](verification/self/totals.json) checked 6,922 declarations from an empty environment at trust level zero, including the earlier existence proof used as a control. Of these, 4,647 lie in the dependency graph of the new results. The kernel rejected corrupted versions of both existence proofs. The replay recorded 5,299 theorem statements and found no axiom or quotient primitive in the checked dependencies. Lean's type theory and the kernel remain the foundation.

The [inventory](verification/self/inventory.tsv) shows the proposition binders and dependencies. Run `python3 -B audit/check_self.py --inventory` to inspect the saved results or `python3 -B audit/check_self.py` for serial kernel replay. The [checker](audit/check_self.py) separately verifies the early deductions, the full equivalences, the records and both comparison examples.
