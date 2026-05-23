# Publishing Audit: Local Evolution And Global Consistency

Source reviewed: `tex/main.tex`  
Generated PDF: `pdf/local-global-geometry.pdf`  
Audit date: May 22, 2026

## Verdict

Promising, but not yet submission-ready.

The paper has a strong central claim:

> geometry is the only mechanism compatible with guaranteed global consistency
> of local evolution.

That claim is interesting and publishable as a short foundations paper if the
manuscript protects it carefully.  The current version has the right theorem
spine, but a referee could still object that the central result is partly
definitional: geometry is defined as descent, and then descent is proved to be
the consistency condition.  That is not fatal, but the paper must say this
cleanly and make the nontrivial content explicit: local laws plus guaranteed
global consistency force descent; any non-descent local presentation either
fails or imports descent through a deeper patching rule.

Best current venue shape: mathematical foundations / philosophy of physics
note, not a pure math research article unless the site/sheaf/stack definitions
are sharpened substantially.

## Major Findings

### 1. The central claim risks sounding circular

The abstract and introduction define geometry as descent-form structure and
then claim that geometry is the only mechanism compatible with global
consistency.  A skeptical referee may read this as:

> If geometry means gluing structure, then gluing requires geometry.

The paper should explicitly separate three statements:

1. Mathematical theorem: global consistency of local laws is the sheaf/descent
   condition.
2. No-free-patching result: if primitive local laws do not satisfy descent,
   some deeper repair structure must supply descent.
3. Interpretive definition: the descent structure is what this paper calls
   geometry.

Recommended fix: rename the main theorem to something like
`Descent is forced by global consistency`, then state the geometry consequence
as a corollary.  That makes the mathematical result less vulnerable to the
charge of being a definition.

### 2. The realization site is under-specified

The manuscript defines a realization site as a category with covers, then uses
fiber products/common refinements and admissible covers.  For publication, this
needs one of two choices:

- a finite-cover model with explicitly chosen overlaps and triple overlaps; or
- a standard Grothendieck topology / site definition.

Right now the text sits between those two.  That is readable, but not fully
formal.  A pure math referee will want the coverage axioms or a finite model
with all restriction maps stated.

Recommended fix: make Section 2 explicitly finite-cover first, and add a
remark that this is the finite presentation of the usual sheaf condition on a
site.  This would also align with the Lean map.

### 3. The no-free-patching theorem needs a more formal statement

The theorem says that if primitive data are not already a sheaf, then external
patching is required.  The proof is correct in spirit, but "external patching"
is still too broad.  The theorem would be stronger if it were stated as:

- Let `P` be a presheaf.
- If `P` is not a sheaf, there exists a cover where uniqueness or existence
  fails.
- Any globally consistent replacement `G` for `P` must be a sheaf/descent
  object.
- Therefore the gluing mechanism lives in `P` itself or in the replacement
  structure `G`.

This avoids a vague dichotomy and turns the theorem into a clean factorization
claim: consistency is either intrinsic to the primitive presentation or belongs
to the completion/quotient/repair structure.

### 4. The stack-valued section is improved but can still be deferred in Lean

The stack section now defines a category-valued evolution assignment, descent
data, morphisms of descent data, and effective descent as an equivalence of
categories.  This closes the main manuscript gap.  For full formalization, the
remaining work is to implement:

- pseudofunctoriality of `U -> E(U)`;
- coherence of restriction functors;
- the equivalence-of-categories layer in Lean.

Recommended fix: leave the stack section in the manuscript, but formalize it
only after the finite set-valued theorem is stable.

### 5. The physical-law and ontology claims need more guardrails

The new "Implications for Physical Laws" section is strong and important.  It
also broadens the paper beyond a math note.  The claim should be guarded this
way:

- The theorem does not prove that every mathematical object in physics is real.
- It proves that the structure responsible for global consistency cannot be
  merely representational if the law is exact.
- Coordinate, gauge, and computational redundancies may remain epistemic or
  representational.

The current text mostly says this, but the abstract and conclusion should be
checked so they do not overstate it as "math is real."  The precise claim is
better:

> the mathematical structure that performs descent is ontological for any exact
> law that relies on it for global consistency.

### 6. The Schrodinger discussion is valuable but needs careful status

The conditional version is now right:

> the paper does not say Schrodinger dynamics is exact; it says that if it were
> exact and intrinsically globally consistent, then its state/evolution
> structure would be ontological or a faithful presentation of deeper ontology.

For publication, this should cite the relevant interpretive debate.  Without
citations, the section reads as internally clear but externally unmoored.
Candidate citation areas:

- wavefunction realism;
- psi-epistemic vs psi-ontic interpretations;
- PBR-type constraints;
- structural realism / mathematical realism in physics.

No need to overload the manuscript, but the paper needs enough references that
readers recognize which debate it is entering.

### 7. The experimental criterion is promising but too programmatic

The current text says experiments should test whether the proposed exact
structure carries global coherence and compatibility.  That is a good
criterion, but it is not yet an experimental proposal.

Recommended fix: present it explicitly as an interpretive criterion, not as a
finished experimental design.  If the paper wants to go further, add one
paragraph naming the kind of signature being sought:

- stability of local readouts with changes in global compatibility structure;
- path/phase/coherence effects not reducible to local sector data;
- overlap/refinement tests where local marginals remain fixed but global
  continuation changes.

This would connect well to the existing Bell/coupled-experiments paper.

### 8. The DRK specialization is now defined, but still very compressed

The acronym is now defined and cited, which fixes the immediate issue.  The
specialization remains brief.  That is acceptable if the paper is upstream, but
the section should not require the reader to already know DRK vocabulary.

Recommended fix: add one sentence explaining that the DRK section is an
example of how a theory supplies the descent object, not evidence for the
general theorem.

## Minor Findings

- The abstract may be slightly long for a short note.  Consider trimming the
  last sentence about DRK and moving it to the introduction.
- The title is good, but a more direct version may be stronger:
  `Local Evolution, Global Consistency, and the Necessity of Geometry`.
- The phrase "only mechanism" is strong.  Keep it, but consistently bind it to
  "without external patching" or "intrinsic global consistency."
- The conclusion repeats the Schrodinger conditional well, but it may be too
  much for the final paragraph unless the philosophy section has citations.
- The bibliography is currently insufficient for publication: it cites only the
  internal DRK paper.  Add standard references on sheaves/descent and on the
  interpretation debate.

## Recommended Revision Order

1. Recast the main theorem as "descent is forced" and make "geometry is forced"
   the corollary.
2. Decide finite-cover versus full site formalism and rewrite Section 2
   accordingly.
3. Formalize the no-free-patching theorem as a replacement/completion theorem.
4. Add references for sheaves/descent and philosophy of physics.
5. Reframe the experimental language as an interpretive criterion unless a
   concrete protocol is added.
6. Add one clarifying sentence to the DRK specialization.

## Publishability Summary

The paper is conceptually strong and now has a distinctive thesis.  Its best
contribution is not "geometry is useful," but:

> an exact physical law with local evolution and guaranteed global consistency
> must contain an ontological descent structure; if the apparent law denies
> that ontology, then it is not exact but effective over a deeper structure.

That is worth developing.  The next revision should make the theorem harder
to dismiss as definitional, then support the philosophy-of-physics claims with
references and careful conditional language.
