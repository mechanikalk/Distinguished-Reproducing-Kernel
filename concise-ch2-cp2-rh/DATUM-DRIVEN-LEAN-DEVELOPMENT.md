# Datum-driven Lean development

**Contributor standard for the compact-dual project**

Keep the datum fixed. Put every new mathematical claim on the proof side of the boundary. A reader must be able to follow each premise of a result back to the same starting point, regardless of who wrote the proof or which branch it belongs to.

The research goal is to recover mathematics and, where the constraints suffice, physics from exact reproduction. That includes recovering the conditions used to describe the datum, then turning the same scrutiny on the rules used to prove the recovery. Full foundational independence remains a research goal. A successful Lean check certifies a specific theorem within its audited foundations.

## Follow the natural path of the datum

**Take a Platonic approach. Ask what the relationships already present require of one another.** Each recovered structure lets us examine the same object more closely. The work is to discover what else must hold for those relationships to remain consistent under exact return.

Recovering arithmetic gives us the ability to write many equations. It gives us no reason to single out any one of them. Do not use the tools we have bootstrapped to rebuild a large external theory and then treat its premises as consequences of the datum. Even a construction with an empty axiom list can encode an arbitrary choice.

**Use external mathematics to guide the sequence of questions.** A paper may suggest what to investigate first, which comparison to make next and which cases might distinguish competing answers. Translate each question into the relationships already recovered. Let the datum determine the answer, even when the result changes the order of investigation or takes us away from the paper.

Before extending the main proof, answer three questions.

1. Which relationships in the existing solution let us ask this question precisely?
2. When all the existing constraints act together on the same object, what do they force? What can still vary without changing the result?
3. Once the question has been asked, can we derive the answer without relying on the external theory or its expected conclusion?

For example, composing two measured shells in both orders gives two readings of the same output. Asking where they must agree leads to a test of the shell weight. Writing a familiar partition sum using the recovered arithmetic is possible too. To claim the datum selects that sum, explain why its terms, their weights and the way they combine follow from the measured relationships. Proving convergence answers a different question.

Keep promising constructions available for exploration. Mark the first choice that still needs justification. Return to the last forced result and look for another relationship that constrains the choice. State exactly what has been recovered internally before attaching an external name.

## Look for what the constraints force together

**Repeat this search whenever a choice appears, a proof stalls or a new result becomes available.** A sequence of questions can be useful even when the proof has several paths that meet. A single condition may leave an entire family of answers. Several conditions on the same object may determine one equation.

- Name the candidate and the remaining freedom. Keep its unit, representatives and domain consistent across the comparisons.
- Look across branches for independent readings of that candidate. Include reverse implications, the other face, equivalent descriptions and the results of composing operations in both orders.
- Apply the readings simultaneously. Showing that each test has some solution leaves open whether one candidate passes them all. Show that a common candidate exists, then prove exactly what every common candidate shares.
- Return to earlier open choices with each new constraint. A choice of representation can remain even when the induced equation is unique. If alternatives survive, identify exactly which result they change.

The [exceptional cubic pair](joint-reflection/EXCEPTION.md) illustrates why to repeat the search. At $z=\pm i\sqrt{3}$ the two distinct pairings give the same readings on both faces. [Compare again after doubling the first input](RHProbe.lean#L22). The exceptional product would have to be both $3$ and $12$. This second comparison resolves the ambiguity exactly.

**When a bound appears, look again for an exact relation.** Check whether both faces, the common unit or a second evaluation already give an equality or a cancellation. A bound can settle an estimate while leaving the intended selection unexplained. State which question it answers.

In the [direct shell comparison](thermodynamics/ThermalExact.lean#L49), the metric and amplitude give $m=P^2$, while the other face's curvature and the quadrance give $mJ=q$. On a nonzero shell, asking when $J^bP^a=q^b$ recovers $a=2b$ exactly. The [separate balance test](thermodynamics/ThermalComposite.lean#L51) uncovers a missing term when two steps are read as one. A proposed construction can pass a convergence test and still fail this composition test.

## Start with the critical-line commit

Use **`4fe8bb34e` · Derive the internal critical line from simultaneous compact-dual comparisons** on `codex/kernel-selection`. Read the [critical-line argument](incidence-line/README.md) alongside [the common datum](polarization/RHPolarSelection.lean#L46). It illustrates how to work from the datum even when an earlier calculation suggests the answer.

The parent commit, `545e6a599` · *Critical line proof for internal prime traces and reflected kernel diagonals*, proved a line restriction for a specified recurrence. The later commit keeps the datum unchanged and separates three questions.

1. [Which transfer do the simultaneous readings force?](prime-selection/README.md) Recover its equation from the readings.
2. [Which line does the comparison force?](incidence-line/RHIncidenceLine.lean#L61) Prove $s+s^*=1$ for the stated null observations independently of the earlier finite trace calculation.
3. [Where do the earlier zeros enter?](incidence-line/RHIncidenceReturn.lean#L67) Identify the finite trace zeros with stationary modes visible at the join. Correspondence with external zeta zeros remains separate.

Follow this pattern in new packages. Start each proof from the same datum. Use the critical-line conclusion only where the argument needs it and supplies its conditions.

## Rules for every contribution

1. **Preserve the datum.** Keep the exact input and supporting definitions of [`polar_select`](polarization/RHPolarSelection.lean#L46) at the critical-line commit. Never move a missing result into the input, a structure field, a typeclass, a notation or a definition of admissibility.
2. **Import no library mathematics or logic.** New proof modules may refer only to audited local project modules. Do not add imports of `Init`, `Std`, `Lean`, Mathlib or third-party packages. Check transitive dependencies and implicit prelude use too. Keep build tools, comparison code and proof loaders outside the mathematical argument.
3. **Derive the operations and the rules.** Lean checks the proof. Its built-in arithmetic, logical operations, decision procedures and data types cannot supply the objects or laws claimed to arise inside the solution. If a proof depends on an unrecovered logical rule, identify it explicitly and leave that part of the independence claim open.
4. **Introduce no independent assumptions.** No `axiom`, `sorry`, `admit`, classical choice, propositional extensionality, quotient soundness, external oracle or unverified computation. No assumed field, dimension, measure, dynamics, predecessor, temperature bound, reset or classification of all possible families.
5. **Prove existence and necessity separately.** Show an actual witness. Where selection is claimed, prove that every allowed alternative agrees in the precise sense claimed. Check that all constraints act on the same candidate.
6. **Keep other work intact.** Work in the separate copy, in a package for the new branch. Preserve the original, the reference commit, existing proof packages and other contributors' work. Document any proposed change to the datum as a separate research question.

If a proof stalls, record the smallest missing implication. Keep the last verified result intact. A failed proof search is evidence about the search. A counterexample must satisfy the complete input and violate the exact proposed conclusion.

## The common starting point

The reference is [`polar_select`](polarization/RHPolarSelection.lean#L46) at commit `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. Use its actual binders and the definitions they depend on. Older files use several propositions called “datum.” The name alone is insufficient to identify the starting point.

Start with a type $X$ of names and a binary relation $Q$ on them. Think of $Q(x,t)$ as an entry in a table of comparisons. Two names have the same row, written $x\sim y$, when they answer every comparison alike. The [direction and agreement definitions](Directions.lean#L8) are

$$
x\in A_k \iff x\sim k\ \lor\ \neg\exists t\,\bigl(Q(k,t)\land Q(x,t)\bigr),
\qquad
x\equiv_k y \iff \forall t\in A_k,\ \bigl(Q(x,t)\leftrightarrow Q(y,t)\bigr).
$$

These define the language in which we test the table. The datum requires three things.

1. **One positive entry.** Some $Q(x,y)$ holds. No point is supplied as the origin or the unit.
2. **Return of entries.** For every $x,k,t$, the entry $Q(k,t)$ holds exactly when there are $o,d,z$ with a blank row at $o$, with $(x,k)$ linked to $(d,o)$ and $(d,o)$ linked to $(x,z)$, and with $Q(t,z)$ true. The [link](profiles/RHViews.lean#L21) compares what all tests invariant under the specified joint projections can distinguish.
3. **Return of local readings.** For every $e$ with $Q(e,e)$ and each $x\in A_e$, there is a table $T$ that works simultaneously for every table $S$ with the same views as $Q$ and every $a\in A_e$. The direct entry $S(x,a)$ agrees exactly with the reading $(T\star(S\star T))(e,a)$. The witness $T$ may have the same views as $Q$ or be empty. It may depend on $e,x$. It cannot be picked afresh for $S,a$.

[Same views](profiles/RHViews.lean#L15) compares the collections of whole rows and columns in each direction. [Reading through a table](profiles/RHViews.lean#L31), written $\star$, matches an entire row against $Q$ before looking up an entry. The [local return description](polarization/README.md) gives both formulas. Exact return uses agreement on the stated readings. A common rescaling or agreement of symmetry groups alone would require a separate proof of equivalence.

## What we are trying to establish

- **Selection.** Derive the unit, arithmetic, geometry and the equations that fix both faces of the kernel. Determine exactly what is unique, at what unit, and up to which equality. The two faces are linked by duality. They cannot be adjusted independently.
- **Recovery.** Prove the way back from the selected solution to the original conditions. Then examine each rule used in that recovery under the same standard.
- **Extension.** Develop arithmetic, geometry, prime and spectral results, and thermodynamics as separate packages with a shared foundation. Earlier papers and formalizations suggest questions and consistency checks. Every dependency must earn its place in the proof.
- **Foundational independence.** Keep the mathematical derivation free of Mathlib and Lean axioms. Track the resources used to construct an inhabited example separately. Ultimately, reconstruct the proof system itself and replace Lean.
- **Physical interpretation.** Derive which equations, weights and laws survive all the constraints together. State explicitly what remains to identify an internal quantity with a physical observation or an external mathematical object.

## Lean is the checker

Keep three questions separate when reviewing a proof.

| Question | Required evidence |
|---|---|
| Did the proof use any Lean axioms? | Inspect `#print axioms` and replay the transitive proof closure from an empty, zero-trust kernel. |
| Did the proof use imported structures or results? | Inspect the source imports, the types and bodies of all reachable declarations, generated declarations and any external proof data. |
| Did the datum itself supply the claimed logic? | Exhibit the internal objects, operations and rules, prove their laws, and trace the justification of each recovery rule. State any remaining reliance on the host logic. |

**The current boundary matters.** [Directions.lean](Directions.lean#L1) explicitly imports `Init`. The locked statement is expressed with Lean types, propositions, quantifiers and connectives. Its proof uses declarations such as `And`, `Or`, `Exists`, `Iff`, `Eq` and their elimination rules. The empty kernel is populated with the dependencies needed for replay. An empty axiom list does not erase those dependencies.

For new general proofs, introduce no additional dependency on Lean's logic or data types beyond the locked selection. The [thermodynamics checker](thermodynamics/check_thermal.py) uses [two shared checks](audit/datum_lock.py#L35). It restricts explicit imports to named local modules. It then compares all reachable declarations with those of `polar_select` and flags any additional name outside `Concise` or `Contact`. A namespace cannot establish provenance. Review the source, generated proof terms and implicit dependencies too.

Apply these tests to each new branch. Audit older work separately. For example, the [saved prime selection proof](verification/prime-selection/kernel.json.gz) of `probe_selection` reaches Lean's `And.elim` beyond the selection baseline. List such dependencies for removal. Do not expand the baseline to absorb them.

Defining an internal conjunction as Lean's `And` and then projecting its two components proves nothing about how the datum generates conjunction. Give an independent relational construction and prove its introduction and elimination laws. Apply the same test to negation, equality, counting and induction.

The distinction already matters for numbers. The general development uses `rc_count`, the rows contained in every predicate containing zero and closed under adding the recovered unit. Powers use `rpow_at`, the corresponding relation generated by multiplication. These constructions still use quantification over predicates. The [general witness](thermodynamics/ThermalReturn.lean#L177) replays without `Nat`. The [separate closed example](thermodynamics/ThermalModel.lean#L19) uses `polar_closed`, whose field construction indexes a tower by `Nat`. Preserve that disclosure until the dependence has been removed and checked.

## How to work on a new claim

### 1. Identify the relationship that motivates the next step

Start with a comparison, operation or consistency requirement already present in the proof. Write one sentence identifying the proposed consequence and what could vary. Distinguish “there is a reading,” “all readings give the same answer,” and “this reading is required by reproduction.” Decide which one the theorem will prove.

If the question is whether an equation is forced, two observables can differ and still induce the same equation. Compare their induced equations on every admissible input. Proving uniqueness of every observable would be a stronger, separate task.

### 2. Trace the missing inputs in both directions

Search for the exact proposition, its equivalent formulations, and conclusions inside conjunctions or existence proofs. Follow both directions of earlier equivalences. Check that the unit, relation, kernel pair and domain match. An equivalent statement proved under stronger hypotheses still needs a supplier for those hypotheses.

Keep a short record of the constraints on each candidate. Update it when another branch supplies a missing fact.

| Needed fact | Where to look | What to check |
|---|---|---|
| Unit and the two selected graphs | [`polar_select`](polarization/RHPolarSelection.lean#L46) | A unit exists and the conclusion applies at every admissible unit. |
| Motion, perpendicular output and agreement | [`polar_local_motion`](polarization/RHPolarSelection.lean#L17) | Use the theorem supplying them from the same input. |
| Arithmetic and chart computations | [`thermal_return`](thermodynamics/ThermalReturn.lean#L20) | Follow the selected solution through `rax_solution_iff` and `au_criterion` to the actual operations and both tables. |
| Return to the starting conditions | [`polar_recover`](polarization/RHPolarSelection.lean#L34) | Supply the solution and the positive diagonal entry at that unit. |

### 3. Keep definitions honest

A definition introduces terminology. It can also hide the answer by restricting which objects qualify. Unfold it before accepting a selection claim.

| Do | Avoid |
|---|---|
| Define a reading using comparisons already available at that stage. Derive its formula independently. | Define an admissible kernel by the cubic equation and then announce that admissibility selects the cubic. |
| Work with agreement of rows and prove invariance under a change of representative. | Identify two names by Lean equality because their rows agree. |
| Derive a result for every allowed unit, or prove independence of the chosen unit. | Fix the convenient unit, phase, scale or orientation and silently discard the others. |
| Derive the needed support, nonzero denominator and inverse law at each use. | Divide before proving nonvanishing or drop a singular case. |
| Prove a condition from the datum before using a theorem conditional on it. | Hide an extra input in the conclusion as `P → result` and report the result alone. |
| Inspect the elaborated proof after automation. | Assume that a tactic is harmless because the source contains no explicit axiom. |

### 4. Test a concrete example of selection

The [shell calculation](thermodynamics/ThermalJoin.lean#L27) is a useful pattern. The diagonal $D$, spread $t$ and curvature $J$ are measured on the same geometry. Write $C=Dt$. The proof supplies a point realizing the product of two readings and proves

$$
J_{12}=D_1J_2+C_2J_1=D_2J_1+C_1J_2.
$$

Hold a measured reference with $J_2>0$ fixed. Replace $J_1$ by a trial value $l$. Agreement of the two orders forces $J_2l=J_2J_1$, hence $l=J_1$. The [reference exists](thermodynamics/ThermalJoin.lean#L90) at the output of the origin. The two orders alone would allow simultaneous rescaling. The measured reference removes that freedom.

Report the scope precisely. This selects the shell reading under that comparison. It does not by itself identify a physical measure.

### 5. Close the proof and audit the path back

Use one public theorem with the locked input. Helper lemmas may take intermediate hypotheses. For each one, show where the public proof obtains it. Read the entire conclusion, including every condition following an implication. Demonstrate that the branch being studied occurs.

Keep four claims separate.

1. From the datum, a result follows in every allowed realization.
2. A concrete realization exists, with a stated construction and dependency list.
3. The selected solution recovers the input conditions.
4. The solution records the proved result.

The [recording rule](polarization/RHPolarSelection.lean#L90) is applied after obtaining a proof. Recording a conditional theorem preserves its hypotheses. A forward and a reverse implication give equivalence. Existence and uniqueness still require evidence. A cycle of implications cannot supply its own first witness.

## The long-term goal is to replace Lean

Lean is a temporary instrument for this research. A future contributor should be able to reconstruct a proposition, check its derivation and extend the library without installing Lean, accepting a Lean theorem on authority or adopting Lean's logic by default. **Every import and every inherited logical dependency is a candidate for elimination.** The present baseline records the work still to do. It grants no permanent exemptions. Even local module imports should eventually be replaceable by derivations from the common starting point.

For each dependency, keep a short record in the package. Name the rule, identify who uses it, link the proposed internal derivation and list the checks run with the old supplier disabled. A rule used to establish its own replacement stays on the list.

| Stage | Evidence required before moving on |
|---|---|
| Inventory the dependency | Identify its first use, the exact capability it supplies, and every downstream claim that needs it. Include implicit imports, elaborated proof terms, equality rules, induction and what the checker takes for granted. |
| Recover the capability | Construct the operation or relation from the datum. Derive its laws, including when an inference is valid. Check whether the derivation itself appealed to the rule being recovered. |
| Remove the old path | Rewrite the consumers, disable the supplier in a separate build and replay the affected proof closure. Keeping a second route to the old supplier fails this test. |
| Make proofs portable | Specify a representation of expressions, binding, judgments and proof steps. A certificate must identify its full statement, its dependencies and each justified inference. A list of theorem names, hashes or reported successes is insufficient. |
| Check independently | Build a small checker that reads those certificates without calling Lean or trusting Lean's output. Check the same examples independently. Reject changed premises, missing witnesses, illegal substitutions, incorrect conclusions and circular dependencies. |
| Replace the development environment | Reconstruct the library and produce and check a new theorem with Lean absent. Apply the same dependency audit to the new prover, its rules and its implementation. Publish the remaining trusted operations and explain how the checker itself was validated. |

A program accepting its own proof of correctness is insufficient evidence of independence. Keep the mathematical recovery of rules, the implementation of the checker and the verification of that implementation as separate claims. If any primitive remains, name it and explain its role.

## Before handing off

Run from this separate copy. Use one guarded Lean process with allocation and resident-memory limits at or below 9,536 MiB. Wait for any existing guarded job. Never bypass the guard or launch a parallel build. The following checks cover the common input and the thermodynamics example.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B thermodynamics/check_thermal.py --replay
```

The saved checks inspect inventories and fingerprints. The last command needs the prepared compiler and base proof archive. It rebuilds in a fresh directory and compares the kernel inventory. For another package, integrate [the shared checks](audit/datum_lock.py) and provide its own replay and negative controls. Running the thermodynamics tests alone cannot certify a new branch.

Every handoff should answer these questions in the package README.

- What guided the choice and order of questions? Which internal relationships supply each answer?
- What does the public theorem say in plain English, and where is its Lean statement?
- Which quantities are defined, which are constructed, and which are forced uniquely? What equality is used?
- Which constraints act on the same candidate? What do they force together, and which earlier choices did you revisit?
- Where is each intermediate premise discharged? Which cases and alternative candidates were tested?
- What proves nonvacuity? What does the model use that the general theorem does not?
- What imports, host rules and external proof data remain? Which checks actually ran?
- What is the first open implication, and what would count as a proof or a counterexample?

**If a claim cannot pass this review, narrow the claim and keep the research goal open. Never strengthen the datum to make the claim pass.**
