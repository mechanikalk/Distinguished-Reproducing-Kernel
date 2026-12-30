# Reading the proof back from the same tables

Can the recorded propositions supply the rules needed to apply them again? The answer for the audited collection is yes. This includes the theorems for constructing the model, recovering the datum, and repeating the reading. The answer depends on what was recorded. A bare implication still needs its hypotheses.

## One input to the translation

Write \(Z\) for the conjunction of every theorem in the replay, each with its original quantifiers. Let \(B\) be the family of checked applications on a common frame. For example, applying a theorem about moving a point may supply the plane, the motion and the unit, while leaving the point and its admissibility condition quantified. The [frame specification](RHBook.lean#L33) describes the available arguments.

The kernel checks the translation
\[
                  Z\ \longrightarrow\ \mathrm{AtSolution}(B).
\]
The variable on the left is the sole input. To build the right side the audit reads each needed theorem by left and right projections from that variable. In particular it retrieves the proof identifying the walk with the lattice and the proof supplying the original source. It then uses the same arguments and leaves the same remaining quantifiers as the direct frame calculation.

The [projection index](verification/native/projections.tsv) lists the position and route of every theorem in the independent arithmetic replay. A zero goes left and a one goes right. A leaf can itself be a conjunction. The code stops at the theorem boundary, even when its statement begins with “and.” The following example gives the exact grouping convention for five theorems.

| Position | Route in \(((A\land B)\land(C\land D))\land E\) |
|---|---|
| \(A\) | 000 |
| \(B\) | 001 |
| \(C\) | 010 |
| \(D\) | 011 |
| \(E\) | 1 |

The [driver](audit/BookCheck.lean.inc) checks every route against the actual proof tree. The [inventory reader](replay.py) independently reconstructs the tree from the theorem order. The driver rejects any direct theorem constant in the translated proof body before binding the input of type \(Z\). This restriction concerns the proof of the applications. The statements themselves, their definitions and the original proof of \(Z\) retain their dependencies.

## What is recovered on the original tables

The [observation test](RHObservedPair.lean#L21) requires three concrete facts on the displayed names.

- There is an origin at which the [axis and label tests](RHAxis.lean#L21) hold.
- The contact observation at the displayed unit produces both displayed tables.
- The compact table admits a full reply.

Call this conjunction \(O(Q,e,K,L)\). The [reverse proof](RHObservedPair.lean#L27) reconstructs a frame from the axis test. It uses the observation to identify the tables and the full reply to justify the continued comparisons. It does not assume the formal datum, a solution, or a record-writing rule. The [single-record equivalence](RHObservedPair.lean#L54) is
\[
 \mathrm{Member}_{K,L}\bigl(Z\land O(Q,e,K,L)\bigr)
 \quad\Longleftrightarrow\quad
 Z\land\mathrm{Ongoing}(Q,e,K,L).
\]
The observations supply information about the particular tables. Storing a collection of universal implications on an arbitrary pair would give no such information.

The [reapplication proof](RHReapply.lean#L37) reads the record, instantiates the translation above and recovers one marked frame on the same carrier. The choice of origin, motions, orientation, unit and presentation precedes the choice of a history. At every endpoint the proof obtains both applications, the datum, the joint geometric results and the observations needed for another reading. The occupied-row construction still applies if the original name space has redundant names. Nothing in this argument turns an arbitrary set of names into an admissible state.

## Applying the rules to themselves

A [single step](RHReapply.lean#L51) keeps a proposition together with its application, the translation for obtaining that application, the local reapplication result, the rule for deriving that result, and the equivalence for reading the observations. [Depth](RHReapply.lean#L58) means membership in every collection containing the original proposition and closed under that step. It covers zero or any finite number of steps. It needs no count supplied from outside the proof.

[Readback](RHRefold.lean#L58) can begin at any such depth after a further history without assuming the final tables valid. In the other direction, the [refolding theorem](RHRefold.lean#L75) uses a valid observed record at one depth to build the record at any other depth on every later pair. The proof records the new rules there as well. In particular, [using the stored rule](RHReapply.lean#L80) recovers the application and replay law without calling the model constructor. [The closed example](RHRefold.lean#L97) retains the witnesses from the original book. [Its reader](RHRefold.lean#L108) applies the stored implication instead of projecting the stored conclusion.

## How the earlier source conditions enter

The [chart theorem](RHRefold.lean#L23) proves nineteen consequences of one compact presentation. These are outputs of the proof. Their number is incidental and is distinct from counting the definitions inside the historical predicate `Start`. The proof obtains commutativity from the reciprocal panel, combines the chart's geometry and contact witness to get `Start`, recovers the dual tests, and identifies the original source on the presented table
\[
                     \widetilde K(x,y,z)=K(Fx,Fy,Fz).
\]
This uses the same map \(F\) in both inputs and the output.

The [application register](verification/native/applications.tsv) counts only direct matches. Five uses of the two source conditions need more than the fixed chart in that register. Their proofs are checked separately.

| Use | How the input is obtained |
|---|---|
| `factor_of_form` | [Transfer the start condition](RHSourceReturn.lean#L23) to the auxiliary factor's own contacts. |
| `pure_back_flip` | [Recover the comparison frame](RHFeedback.lean#L48) on the links of the compact face, together with the compact geometric start. |
| `OrbitSource.height_unique` and `OrbitSource.incidence_same` | [Compare two sources](RHSourceReturn.lean#L44) obtained independently from the initial and later presentations. The history supplies entry agreement. |
| `OrbitSource.marks` | [The same comparison](RHSourceReturn.lean#L34) proves uniqueness for any alternative source marks on the later table. An alternative is tested conditionally. Existence at the displayed marks is proved. |

[The comparison record](RHSourceReturn.lean#L59) includes the initial case and all later endpoints. It does not assume a second source. The tests check that the two frame applications supplying these comparisons have no unmatched arguments.

## What the kernel checks

The driver submits thirteen additional theorem declarations to the fresh kernel after replaying the source inventory. They are temporary audit terms. Each insertion has to typecheck.

| Audit terms | Purpose |
|---|---|
| `AllStatements`, `OnOneFrame` | Construct the original conjunction and a direct proof of the applications for comparison. |
| `FromRoster` | Derive the applications from one variable of type \(Z\), including the two additional suppliers for the walk and the chart. |
| `SameModel`, `ReadWhole`, `AppliedAgain` | Use the translation on the original conjunction to construct the book, read it, then use that translation again on the recovered conjunction. The direct comparison proof is not an input here. |
| `ProjectedReturn`, `ProjectedRead` | Under a variable of type \(Z\), retrieve the model construction, roster extension and reader by projection and check their composition. |
| `Returned`, `ReadReturned` | Check the return on the original witnesses and read the statements, application and arbitrary finite refolding law. |
| `Extended`, `ReadBoth`, `ReplayBook` | Check the earlier existential form of extension, extraction and reconstruction. The extension now reads the original statement from the book. |

The kernel must reject a damaged existence proof, the bare universal implications substituted for the applications, a read of the enlarged information from an ordinary book, and the identity on \(Z\) substituted for the translation. The test suite separately corrupts source edges, projection paths and the list of applied theorems.

## Scope

The roster comprises the named source theorems and their audited dependencies in this package. The replay is finite and versioned. It includes the general theorems used to perform the recovery itself. It does not include the thirteen subsequently assembled audit terms as new leaves of their own input.

The evidence supports a precise claim. These checked proof terms require no axiom declaration in the empty, trust-zero Lean environment. This includes no use of propositional extensionality, quotient soundness or classical choice. The proof still uses Lean's rules for typing, inductives, universes, reduction and proof checking. It does not certify its own kernel.

A theorem asserting \(P\to Q\) has been proved as an implication. Its record does not supply \(P\) at arbitrary inputs. The finite projection procedure also does not search for a proof of every semantically true sentence. In particular the historical completeness questions for the separate arithmetic proof checker are outside this roster. A theorem of that form would require a witness to an accepted derivation, with no roster of existing proofs given in advance.
