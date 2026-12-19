# Hilbert–Pólya from the datum

[Running research list](../RESEARCH-TOPICS.md) · **Active goal, open proof** · Started 2026-12-18

## What would settle it

Recover a Hilbert space and a densely defined self-adjoint operator $H$ with discrete spectrum from the selected geometry, independently of any list of zeros. Prove the multiset identity

$$
\operatorname{Spec}(H)
= \left\{-i(\rho-\tfrac12) \;\middle|\;
     \zeta(\rho)=0,\quad 0<\Re\rho<1\right\}.
$$

Each eigenvalue must occur with the order of the corresponding zero. Include both signs and exclude all extra spectrum. The **full complex displacement** matters. For $\rho=\beta+i\gamma$ the proposed eigenvalue is $\gamma-i(\beta-\tfrac12)$. Its reality would force $\beta=\tfrac12$. Comparing only $\gamma$ would discard the quantity that needs to vanish.

Recover the arithmetic function independently and prove its identification with classical zeta. The construction may use neither RH, GRH, simplicity, nor a stipulated spectral correspondence. If the arithmetic route produces the Gaussian product $\zeta(s)L(s,\chi_{-4})$, isolate the Riemann factor and account for orders at shared zeros.

## What we can use

- [Simultaneous comparisons](../incidence-line/RHIncidenceLine.lean#L61) force $s+s^*=1$ for specified nonzero null observations. [The return theorem](../incidence-line/RHIncidenceReturn.lean#L67) matches finite trace zeros to stationary trials on a repeated string with a visible midpoint. The [closed example](../incidence-line/RHIncidenceLine.lean#L117) shows that the test is inhabited.
- [A decisive check](../zeta-axis/IDENTIFICATION.md#L72) separates the two questions. At $s_0=(1+i)/2$ the two-step norm-two trace vanishes. Here $|2s_0-1|^2=1$, while the ordinary analytic argument gives $|2s-1|^2>15$ at every strip zero. Any proposal that keeps this mode at this parameter in the final spectrum fails. The analytic estimate is outside the Lean proof.
- [The earlier diagonal model](../../papers/riemann-hypothesis/tex/main-arithmetic-root-representation.tex#L626) indexes a basis by the Gaussian zeros. It illustrates how to count multiplicities, but takes the zeros as input. [The earlier radial analysis](../../v2/research/hilbert-polya/notes/arithmetic-closure-from-dirichlet-grh.txt#L197) reports atomless spectral measures for the unchanged scalar radial operator. Taking copies cannot give the required atoms. These comparisons guide the search and add no imports.

## First extension · compare two modes of the same relation

[GraphPair](../incidence-line/RHGraphPair.lean#L28) and [GraphNull](../incidence-line/RHGraphPair.lean#L63) already allow this question. A null observation pairs to zero against every member of the same relation. The [line proof](../incidence-line/RHGraphLine.lean#L68) uses the observation itself. What follows from testing two observations against each other in both orders?

Keep the unit, the two faces, the finite sum and the relation fixed. Write the observations as $(x,r)$ and $(y,t)$, and their squared shifts as $z$ and $w$. Let $m$ denote the total pairing of the inputs and $A$ the total pairing of the responses. The question is whether the existing comparisons force

$$
A+zm=0,\qquad A+wm=0.
$$

The second reading initially has its arguments reversed. Derive the conjugation of the total and the reality of the squared shift from the existing self-comparison. If both equations hold, distinct squared shifts force **both** pairings to vanish. Test this on two actual observations of one relation. Opposite displacements have equal squares, so this comparison alone cannot distinguish their signs.

This route needs no chosen matrix, closing phase or arithmetic encoding of a Hilbert space. The [cyclic determinant calculation](../LOOPS.md#L61) is an exploratory comparison only. Revisit it if the recovered relations give a reason to close the string that way.

## Questions to revisit as the internal results grow

- **Selection.** Determine which relation, if any, the existing comparisons single out. If it uses words, derive how they are combined, weighted and refined. Require a common candidate to satisfy both faces, reversal and composition. Explain what removes the mode at $s_0$. If two compatible choices give different spectra, record the first comparison on which they disagree.
- **Operator.** First determine whether the recovered relation is single-valued and whether it forces a domain and action. Justify any passage to a completion and its inner product. Prove equality with the adjoint including domains, discreteness and exhaustion. If using the [resolvent route](../../papers/riemann-hypothesis/root-packet-proof/SOURCE_TRACE.md#L57), prove the finite coefficient identities and the operator limit for that very realization.
- **Arithmetic.** Prove both directions of the zero correspondence and equality of multiplicities. A determinant in $s(1-s)$ identifies $s$ with $1-s$. Recover the signed spectrum and check the change in order at $s=1/2$ separately. A line bound alone cannot give these identifications.

## Proof and audit requirements

Follow the working copy’s `DATUM-DRIVEN-LEAN-DEVELOPMENT.md` at every step. Keep the [selection input](../polarization/RHPolarSelection.lean#L46), [directions](../Directions.lean) and [views](../profiles/RHViews.lean) fixed at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. The inputs are a type, its binary relation, one positive entry and the two return equalities.

- Work at every recovered unit. Compare representatives by `SameRow`. Discharge every auxiliary hypothesis, including any axis separation needed by earlier helpers. Keep observable definitions separate from proofs of necessity. Construct an actual witness before using the recording rule.
- Expose the original binders, check all conditions in the conclusion, recover the input via [polar_recover](../polarization/RHPolarSelection.lean#L34) and instantiate the result using [polar_closed](../polarization/RHPolarSelection.lean#L111). Separate model-only dependencies from the general proof.
- Use only audited local proof modules. Add no axioms, placeholders, library mathematics, host logical rules or native arithmetic to the general argument. Inventory inherited dependencies and their proposed removal.
- Check headers, transitive dependencies, inventories and kernel binder domains with the shared datum lock. Require a package ledger, negative controls and fresh empty-kernel replay through the single-process guard, with allocation and RSS each at most 9,536 MiB.

**Verification status.** This entry defines a proof target. It adds no Lean declarations, imports or proof certificates. The linked results retain their original scope. Record each new public theorem here with its premise audit, closed witness, replay and counterexample tests.
