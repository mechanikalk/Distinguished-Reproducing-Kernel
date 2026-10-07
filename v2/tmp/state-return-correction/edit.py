from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path('/Users/socrates/projects/physics/fpl/v2')
OUT = ROOT / 'tmp/state-return-correction'
OUT.mkdir(parents=True, exist_ok=True)
before = {}

def write(rel, text):
    p = ROOT / rel
    if rel not in before:
        before[rel] = p.read_bytes()
    p.write_text(text)

def replace(rel, old, new):
    s = (ROOT / rel).read_text()
    if s.count(old) != 1:
        raise ValueError((rel, old[:100], s.count(old)))
    write(rel, s.replace(old, new))

def after_title(rel, text):
    s = (ROOT / rel).read_text()
    title, rest = s.split('\n\n', 1)
    write(rel, title + '\n\n' + text + '\n\n' + rest)

def append(rel, text):
    write(rel, (ROOT / rel).read_text().rstrip() + '\n\n' + text.strip() + '\n')

rc = 'output/pdf/lean-review-guide/review_content.py'
re = 'output/pdf/lean-review-guide/review_english.py'
b = 'output/pdf/lean-review-guide/build_review.py'

replace(rc, "[('Closure', 'ClosureProposal'), ('Closure', 'WellDefined')],",
        "[('Closure', 'ClosureProposal'), ('Closure', 'WellDefined'), ('Closure', 'transition_carries_both')],")
replace(rc, 'Being a function makes its output unique.',
        r'Write $\operatorname{Tr}(\Sigma,\Sigma^{\prime})$ for an admitted reproductive transition, defined in Step 02. Exactness concerns the returned kernel; the successor may change.')
replace(rc, r'''\forall \Sigma,K',\Sigma',K'',\Sigma''\;\bigl(O(\Sigma,K',\Sigma')\land O(\Sigma,K'',\Sigma'')\\
\Longrightarrow K'=K''\land \Sigma'=\Sigma''\bigr).''',
        r'''\forall \Sigma,\Sigma'\;\bigl(\operatorname{Tr}(\Sigma,\Sigma')\Longrightarrow\\
O(\Sigma,K,\Sigma')\land C(K,\Sigma)\land C(K,\Sigma')\bigr).''')
replace(rc, 'This is a data definition, not an existence theorem for a DRK realization. Later structures restrict which states and outputs count as admitted reproduction.',
        r'The first two lines describe the proposal. The last two follow from an admitted transition: the action returns $(K,\Sigma^{\prime})$ and both endpoints properly carry $K$. Neither $\Sigma^{\prime}=\Sigma$ nor $\Sigma^{\prime}\ne\Sigma$ is required.')
replace(rc, r"\forall \Sigma,\Sigma',\Sigma''\;[\operatorname{Tr}(\Sigma,\Sigma')\land\operatorname{Tr}(\Sigma,\Sigma'')\Rightarrow \Sigma'=\Sigma''].",
        r"\forall \Sigma,\Sigma'_1,\Sigma'_2\;[\operatorname{Tr}(\Sigma,\Sigma'_1)\land\operatorname{Tr}(\Sigma,\Sigma'_2)\Rightarrow \Sigma'_1=\Sigma'_2].")
replace(rc, 'Two values of the same function must be the same pair. Equality of first components rules out drift; equality of second components gives a unique successor.',
        r'The same input has one action value. Its first component rules out kernel drift; its second component gives one successor. Line 03.3 compares two descriptions of that output, not the input with its successor. Determinism does not imply $\Sigma^{\prime}=\Sigma$.')
replace(rc, 'Forward closure gives $\\operatorname{next}(A)\\subseteq A$; the predecessor clause gives the reverse inclusion. Induction builds finite histories and the forward orbit.',
        r'Forward closure gives $\operatorname{next}(A)\subseteq A$; predecessors give the reverse inclusion. This is equality of sets, not $\operatorname{next}(\Sigma)=\Sigma$ pointwise. Induction builds the actual, possibly changing, history.')
replace(rc, 'Along an admitted curve the first component is constantly $K$. Its derivative is zero. The second component is the actual derivative of $\\operatorname{next}$ along the curve.',
        r'Along an admitted curve only the first component is constantly $K$. The second component has the actual derivative of $\operatorname{next}$. Neither a zero state derivative nor equality of successive states follows.')
replace(rc, "card('Stationary return and horizontal-phase balance',", "card('Stationary kernel return and response balance',")
replace(rc, 'This is stationarity with respect to the state or an admitted curve. It does not assert that the spatial function $K(z,w)$ has zero gradient. No separate vanishing of an angular contribution is required.',
        r'This is stationarity of the returned kernel as the state varies, not stationarity of the whole state. It does not assert a zero spatial gradient of $K(z,w)$. No separate vanishing of an angular contribution is required.')
replace(rc, 'Choose a presentation and apply uniqueness of limits. Combining \\texttt{Realizes} with a transition gives a stable exact pair.',
        r'Choose a presentation of the same input and apply uniqueness of limits. Combining \texttt{Realizes} with a transition gives the stable pair $(K,\Sigma^{\prime})$. Different inputs may have different successor components.')
replace(rc, r'For idempotence, $\operatorname{next}^2=\operatorname{next}$. The response-gap construction tests selected abstract interfaces only.',
        r'For the fixed-state diagnostic only, add $\operatorname{next}^2=\operatorname{next}$; this is not a datum requirement. The response-gap construction tests selected abstract interfaces only.')
replace(rc, 'The future-detection premise must be proved by the actual evaluator; recursion alone does not supply it. The half-turn model is not established as a realization of the full intended geometric datum. It diagnoses which interface clauses do or do not force exhaustion.',
        r'Without idempotence, the fixed-state conclusion does not follow. Neither mandatory state equality nor mandatory inequality is established for full DRK. Future detection needs proof from the evaluator. The half-turn is a weaker-interface diagnostic, not a full DRK realization.')

replace(re, 'Take any state and any two proposed output pairs. If the action returns both pairs from that same state, then the next line applies.',
        'For every admitted reproductive transition from a state to its successor, the next line holds.')
replace(re, 'The two returned kernels must be equal, and the two successor states must be equal. This completes the uniqueness statement begun above.',
        r'The action returns the same maintained kernel $K$ together with $\Sigma^{\prime}$, and both states properly carry $K$. The successor is not required to equal the input; it is not required to differ either.')
replace(re, 'If two transitions start at the same state, their successor states are equal.',
        r'The two proposed successors of one fixed input are equal because the action is a function. This does not equate either successor with the input, nor two successive states in a history.')
replace(re, 'The actual update maps the admitted set onto itself. Start the orbit at $\\Sigma$ and obtain each next state by applying that same update.',
        r'The update maps the admitted set onto itself; it need not fix its individual states. Start at $\Sigma$ and repeatedly apply the same update.')
replace(re, 'If two outputs are stable at the same state, they are equal, under the limit-uniqueness assumptions listed above.',
        'Two stable outputs for the same input are equal under the listed limit-uniqueness assumptions. This compares output descriptions, not input and successor.')
replace(re, 'For every operator in the stated class, exact kernel return is equivalent to its adjoint followed by the operator being the identity.',
        'For every operator in the stated class, exact kernel return is equivalent to its adjoint followed by the operator being the identity. The operator itself need not be the identity.')
replace(re, 'If the update is idempotent, it maps the admitted set onto itself exactly when it fixes every admitted state.',
        'With the additional idempotence hypothesis, the update maps the admitted set onto itself exactly when it fixes every admitted state. Idempotence is not inferred from exact kernel return.') if 'If the update is idempotent, it maps the admitted set onto itself exactly when it fixes every admitted state.' in (ROOT/re).read_text() else None

replace(b, "'paired_logic_lines': sum(len(c['logic_lines']) for c in CARDS),",
        "'paired_logic_lines': sum(len(c['logic_lines']) for c in CARDS),\n    'review_revision': 'Exact kernel return; whole-state equality is not required',\n    'proof_validation_reused': True,")
replace(b, "Exact reproduction requires its first component to be $K$.",
        r"Exact reproduction requires its first component to be $K$. The successor remains admitted and properly carries $K$; neither $\Sigma^{\prime}=\Sigma$ nor $\Sigma^{\prime}\ne\Sigma$ is imposed.")
replace(b, 'The prime does not mean a second independently chosen state.',
        'The prime names the returned state, which may differ from the input. Same-input output uniqueness is a separate property of the functional action (Step 03).')
replace(b, 'This notation-and-interface revision was checked with \\texttt{lake build Drk} and the complete registered example/axiom audit. It uses Lean 4.29.1 and the pinned dependencies. The embedded validation record contains the run details and exact source hashes, which the builder checks before exporting this PDF. Existing working-tree changes are included; no commit or clean-tree status is implied.',
        r'This document correction clarifies exact kernel return and evolving whole states; it changes no Lean source or theorem hypothesis. The unchanged Lean snapshot passed \texttt{lake build Drk} and the complete registered example/axiom audit on 30 September 2026, using Lean 4.29.1 and pinned dependencies. Those results are reused after checking source hashes against the embedded validation record; no new proof run is claimed. Existing working-tree changes are included.')
replace(b, 'the record of the completed proof audit for this revision.', 'the completed proof audit for the unchanged Lean snapshot.')
replace(b, "source hashes and the provenance of this revision's build and axiom audit.", 'source hashes and provenance of the reused build and axiom audit.')
replace(b, 'UNIFIED NOTATION EDITION  |  30 SEPTEMBER 2026', 'KERNEL RETURN CORRECTION  |  30 SEPTEMBER 2026')
replace(b, 'Unified kernel and state notation, line-by-line English, and checked Lean connections; 2026-09-30', 'Exact kernel return with an evolving whole state; line-by-line English and checked Lean connections; 2026-09-30')

after_title('docs/kernel-state-notation.md', '''**September 30 review correction:** exact reproduction returns the maintained
kernel with an admitted successor: `T_K(Σ) = (K, Σ′)`. Both states properly
carry K. There is no foundational requirement `Σ′ = Σ`, and `Σ′ ≠ Σ` has
not been added. FOL 01.4 now states this reproductive law explicitly.''')
append('docs/kernel-state-notation.md', '''## Kernel return and state evolution: dependency audit

The previous FOL 01.3–01.4 compared two outputs of **one fixed input**.
Its equality `Σ′ = Σ″` was determinism, not `Σ′ = Σ`. That valid fact now
appears only in Step 03, with two proposed successors labelled `Σ′₁, Σ′₂`.
Step 01 instead states that a reproductive transition returns `(K, Σ′)` and
both endpoints properly carry K. Step 02 defines transition and admission.

The audit of active Lean definitions and uses found no general frozen-state
premise to remove. These distinctions govern the review and its notes:

| Statement / source | Meaning and dependency |
| --- | --- |
| `Closure.Transition`, `transition_carries_both` | Exact first component K; admitted input and successor, each properly carrying K. No equality between them. |
| `transition_output_unique`, `reproduces_iff_output_admitted` | Equality identifies two descriptions of one function output. It does not identify input with successor. |
| `Analytic.Presentations.stable_unique` | Equivalent presentations of the same input have one common output. Different inputs need not have the same successor. |
| `RecursiveResponse.admitted_image_eq`, `orbit_output` | `next(A)=A` is setwise closure with predecessors, not pointwise `next(Σ)=Σ`. The orbit feeds each actual successor into the next evaluation. |
| `ProducedResponse`, `ReturnBalance` | The returned kernel has zero variation; the successor retains its own response. Kernel stationarity is not state stationarity. |
| `KernelTransport.adjoint_comp_eq_id` | `T* T = I` is kernel/inner-product preservation, not `T = I` on states. |
| `WholeStateResponse.admitted_fixed_of_idempotent` and `SectionRecursion` | Fixed states and constant histories require the additional hypothesis `next ∘ next = next`. All active applications retain that hypothesis or prove it for the specified projection. It is not obtained from the datum. |

The idempotence theorem is used within the conditional section-state analysis
and its checks. A source search found no invocation of `transition_output_unique`
inside the active selection modules; its check confirms the stated functional
property. The correction therefore changes explanation and tracking, not Lean
proofs or C7 hypotheses.

The existing [evolving-state checks](../checks/KernelRealizationChecks.lean)
prove `(1,n) ↦ (1,n+1)` with kernel 1, admitted predecessors and renewed
admission. The [stationary checks](../checks/ClosureChecks.lean) prove an
abstract stationary branch. These are interface tests, not full intrinsic DRK
realizations. Together they show that this interface requires neither equality
nor inequality of consecutive states. Whether the **full intended datum**
forces `Σ′ ≠ Σ` remains an open derivation. Proper carriage `K ⊊ Σ` and
`K ⊊ Σ′` alone does not compare Σ with Σ′. Strict growth `Σ ⊊ Σ′` would be
stronger still; the published-source divergence remains recorded as V2-001.

The PDF, its English readings, and current notes were corrected together.
Lean source and check hashes remain those of the completed 23-file / 408-report
audit above. This documentation correction reuses that validation; it does not
claim another build or axiom audit.''')

replace('docs/issues.md', '| V2-027 |', '| V2-028 | Review ambiguity corrected; stronger inequality open | Old FOL 01.4 compared two outputs of one input and could be read as requiring a frozen state. The corrected line states exact K return and proper carriage of both endpoints; no `Σ′ = Σ` premise occurs in the general Lean closure. | Keep same-input determinism separate from state stationarity. `Σ′ ≠ Σ` is not added; any derivation from the full datum remains to be established. Fixed-state diagnostics retain their explicit idempotence hypothesis. See [the audit](kernel-state-notation.md#kernel-return-and-state-evolution-dependency-audit). |\n| V2-027 |')
replace('docs/issues.md', 'The structural DRK interface does not imply it; the check file supplies a stationary abstract model.',
        'The structural DRK interface implies neither fixed states nor obligatory change; its checks include stationary and evolving abstract models. A full-datum proof of `Σ′ ≠ Σ` also remains open (V2-028).')
replace('docs/issues.md', 'The section projection fixes admitted states and velocities;', 'For the explicitly idempotent section projection, predecessor admission fixes states and velocities;')
replace('docs/roadmap.md', 'restrictions and finite histories. Check their source correspondence before',
        'restrictions and finite histories. Exactness fixes K, not the whole state.\n   The [state-return audit](kernel-state-notation.md#kernel-return-and-state-evolution-dependency-audit)\n   keeps mandatory state change open and idempotence conditional. Check source correspondence before')

for rel in ['docs/lean-state-review-2026-09-22.md', 'docs/lean-state-review-assumptions-2026-09-22.md']:
    after_title(rel, '''**September 30 clarification:** exact return is `T_K(Σ) = (K, Σ′)`;
it does not require `Σ′ = Σ`. Nor is `Σ′ ≠ Σ` assumed. Same-input output
uniqueness, setwise admission closure and zero kernel variation must not be
read as freezing the state. Fixed-state results are conditional on idempotence.
See the [dependency audit](kernel-state-notation.md#kernel-return-and-state-evolution-dependency-audit).''')

after_title('papers/distinguished-reproducing-kernel/claims.md', '''Exact kernel return retains K while allowing the whole state to evolve.
Neither `Σ′ = Σ` nor `Σ′ ≠ Σ` is a general premise; both endpoints must
remain admitted and properly carry K. See the [state-return audit](../../docs/kernel-state-notation.md#kernel-return-and-state-evolution-dependency-audit).''')
replace('papers/distinguished-reproducing-kernel/claims.md', 'An admitted input returns K and another admitted state;', 'An admitted input returns K and an admitted successor, which may differ from the input;')
replace('papers/distinguished-reproducing-kernel/lean.md', 'Given action is a partial function; input admitted and specified output',
        'Given action is a partial function; input admitted and specified output. Uniqueness compares two outputs of that same input, not input with successor')
replace('papers/distinguished-reproducing-kernel/lean.md', 'Idempotent update and predecessor admission fix states and admitted variations, without ambient openness.',
        'An additional idempotence hypothesis, together with predecessor admission, fixes states and admitted variations without ambient openness; state equality is not a datum premise.')

replace('papers/no-free-parameters/section-recursion-calculation.md', 'Every admitted section-state history is consequently constant: aₙ=a₀.',
        'For this idempotent section update, every admitted history is consequently\nconstant: aₙ=a₀. This uses P_K²=P_K in addition to predecessors; exact K\nreturn alone does not make the history constant.')
replace('papers/no-free-parameters/whole-state-response.md', 'every admitted state is fixed by an idempotent content update. Where the',
        'every admitted state is fixed **when the content update is additionally\nidempotent**. Neither idempotence nor state equality follows from exact K\nreturn. No requirement of state inequality is added either. Where the')
replace('papers/no-free-parameters/recursive-closure.md', 'production fixes its admitted states, and all admitted variations are',
        'production together with that update\'s idempotence fixes its admitted states, and all admitted variations are')
replace('papers/no-free-parameters/recursive-closure.md', 'The maintained K is the same\nthroughout.',
        'The maintained K is the same\nthroughout; `Σₙ₊₁ = Σₙ` is not required. The equality f(D)=D is setwise,\nnot a statement that f fixes each state. Mandatory inequality is not\nestablished either.')
replace('papers/no-free-parameters/return-stationarity.md', 'to vanish. For any continuous real-linear scalar readout of R_K on a real',
        'to vanish, and it does not equate the successor with the input. Here\n“stationary” describes the returned kernel component only. For any continuous\nreal-linear scalar readout of R_K on a real')
replace('papers/no-free-parameters/claims.md', 'the explicit source projection. Its admitted states and variations are fixed;',
        'the explicit source projection. Its idempotence together with predecessor\nadmission fixes its admitted states and variations; this is not a general\nconsequence of exact K return;')
replace('papers/no-free-parameters/lean.md', 'For the source projection action, prior production fixes admitted states and all admitted curve velocities.',
        'For the explicitly idempotent source projection action, prior production fixes admitted states and admitted curve velocities. Idempotence is an additional hypothesis, not a consequence of exact K return.')

append('docs/verification.md', '''September 30, FOL 01.4 state-return clarification: the review now states
exact return of K with an admitted successor, without requiring that the
successor equal the input. The former formula compared two outputs of one
input; that functional uniqueness remains correctly labelled in Step 03.
The [dependency audit](kernel-state-notation.md#kernel-return-and-state-evolution-dependency-audit)
covers the closure, recursion, analytic uniqueness, response and conditional
idempotence results. Related review notes, claim records, the roadmap and
issue V2-028 now distinguish these statements. Mandatory `Σ′ ≠ Σ` remains
unproved for the full datum and was not inserted.

No Lean sources, theorem hypotheses, or check files changed in this
documentation correction. The completed 3,075-job build and 23-file / 408-report
axiom audit are reused after checking their source/check hashes. The corrected
PDF is regenerated with paired FOL/English lines and source links; its document
verification is recorded in `output/pdf/lean-review-guide/review-verification.json`.''')

with zipfile.ZipFile(OUT / 'before.zip', 'w', zipfile.ZIP_DEFLATED) as z:
    for rel, data in before.items():
        z.writestr(rel, data)
    for p in (ROOT / 'output/pdf/lean-review-guide').iterdir():
        if p.is_file() and str(p.relative_to(ROOT)) not in before:
            z.write(p, str(p.relative_to(ROOT)))
    z.write(ROOT/'output/pdf/drk-lean-step-by-step-review.pdf', 'output/pdf/drk-lean-step-by-step-review.pdf')
(OUT/'changed-files.json').write_text(json.dumps({rel: {'before':hashlib.sha256(data).hexdigest(), 'after':hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()} for rel,data in before.items()}, indent=2))
print(f'Updated {len(before)} authored files; prior versions backed up.')
