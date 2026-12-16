# The return datum in English

## The proposed principle

> The relationships of a whole state express a rule of comparison. That rule generates an operation on the whole state. The operation must return exactly the rule that generated it, together with a successor state whose relationships express that same rule. Every state admitted to this process must itself arise from such an operation, and its successor must be admitted to the same process.

The question is whether there is a nonempty realization of these requirements and, if so, what they force.

## What each word commits us to

**State.** A state consists of the realized relationships, including the content on which the next evaluation acts. Different states can express the same rule.

**Kernel.** The kernel is the invariant rule expressed by the full pattern of relationships. The symbol 𝒦(Σ) means “the rule read from the entire state Σ.” The transformations preserving all comparisons form its symmetry group. Two different rules can have the same symmetry group.

**Generation.** The same construction must explain how the rule determines the operation and which states support it. Picking a transition independently and attaching a copy of the rule to its output would pass a superficial equality test. It would leave generation unexplained.

**Admission.** Every admitted state supports a well-defined evaluation, expresses the rule and carries realized content beyond the rule alone. Each has at least one admitted predecessor that produced it by the same process. This condition does not designate a first state or require a unique predecessor.

**Exact return.** For every admitted input, the operation produces the very same rule and an admitted successor. Reading the successor afresh must recover the returned rule. Where comparisons have numerical values, multiplying all values by a common factor can preserve their symmetries and still fail exact return. The unit of comparison must agree across evaluations.

**Recursion.** Every successor qualifies for the same evaluation. The invariant can remain fixed while the state changes. Whether the requirements select only one invariant structure, up to an agreed notion of equivalence, is a separate mathematical question.

## The additional condition for a growing history

> Every earlier relationship must have an identifiable continuation in the successor, with exactly the same comparison. The successor must also realize at least one new relationship.

Here the rule stays fixed while the record of its applications grows. For example, an earlier table can remain intact inside a larger table. A permutation of the same entries alone would fail the growth condition. A precise implementation must say how earlier entries are identified and when two differently named entries count as the same relationship.

The [original closure definitions](../../papers/distinguished-reproducing-kernel/tex/main.tex) require a predecessor, exact return, and an admitted successor. They allow a stationary state. Strict growth is included here as the further condition proposed for this investigation. The language of a rule read from the whole state expresses the relational interpretation of kernel carriage.

## What the geometric proof currently asks for

The [simultaneous placement draft](signed/SignedAltReport.lean#L103) studies a more specific question using a table of yes-or-no contacts. Its requirements, in English, are as follows.

* **Names and directions.** Two names describe the same row when they contact precisely the same names. Two names are aligned when they describe the same row or have no common contact. The ray of a name consists of all names aligned with it. A blank has no contacts.
* **Reference geometry.** Contact is symmetric. There is a blank and there are two unaligned reference names. A transformation preserving and reflecting all contacts takes the second reference to the first. The first contacts no name on the second ray. Every point either contacts the second ray or belongs to the first. Every point touching the first reference can be taken onto its ray by a contact symmetry.
* **Movement.** Three names are collinear when they are pairwise aligned or share a contact. For each name there must be a transformation preserving and reflecting collinearity that takes it to an image such that some third name lies outside their line.
* **Paired placements.** A placement uses two motions, one in each slot of the contact table. Each motion keeps points on their directions. Together they take contacts to contacts. A placement with a particular column name must send that column name to the first reference in the second slot.
* **Simultaneous return.** Choose any two targets on the first ray. Either one is blank, or each can be reached from the first reference in two placements using the same column name for both steps of its path. The paths may use different column names. Now apply each path's column to the other path's intermediate point. The two mixed placements must be able to reach one and the same endpoint.

All the motions above allow several names for a point. Every input must have an image, and every output must have a preimage. The six placements may initially use different pairs of motions. The [precise test](signed/SignedAltRectangle.lean#L23) specifies which names must agree. The [last checked contact input](../work-intrinsic-return-row-orbit/prior/CoordInput.lean) uses a different, more detailed shift and path condition.

## What would count as closure of the proof

The aim is to derive the geometric requirements together from the return principle, recover arithmetic, logic and geometry, and then recover the propositions and inference rules used in that derivation inside the resulting solution. The intended remaining existence question is whether there is any non-null realization at all.

An entry saying that a proposition holds, a proof of the proposition within the solution, and an external verification that the proof uses no additional axioms are three different claims. The last two require an explicit account of the inference rules and a dependency audit. The deductions from the primitive principle, uniqueness and the audit of the new drafts remain open.
