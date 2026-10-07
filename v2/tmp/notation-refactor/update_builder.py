from pathlib import Path
p=Path('output/pdf/lean-review-guide/build_review.py');s=p.read_text()
s=s.replace("reports = re.findall(r'examples passed; (\\d+) declaration reports checked', audit)","reports = re.findall(r'examples passed; (\\d+) (?:declaration|theorem) reports checked', audit)")
s=s.replace("if len(reports) != 22 or sum(map(int, reports)) != 402:\n    raise ValueError('Expected the completed 22-file / 402-report proof audit')\naudit_summary = 'All 22 check files passed, with 402 declaration axiom reports checked.'", "if len(reports) != proof_validation['audit']['check_files'] or sum(map(int, reports)) != proof_validation['audit']['axiom_reports']:\n    raise ValueError('Audit summary does not match completed proof validation')\naudit_summary = f'All {len(reports)} check files passed, with {sum(map(int, reports))} declaration axiom reports checked.'\nlogic_count = sum(len(c['logic_lines']) for c in CARDS)")
s=s.replace('No Lean source was changed to prepare this document.','The notation and shared interfaces have been consolidated; no step is marked accepted by this editorial revision.')
s=s.replace('This edition preserves Steps 01--34 and their logical statements, adds English beneath every displayed logic line, and appends the recent CH$^2$ commutator calculation as Step 35.',r'This edition keeps the 35-step route and the English beneath each logic line. It uses one maintained $K$ and successive whole states $\Sigma_n$. Step 10 now spells out the shared kernel realization and its proved section identities.')
a=s.index('Symbol & Meaning');b=s.index(r'\bottomrule',a)
s=s[:a]+r'''Symbol & Meaning\\\midrule
$K$ & The one maintained kernel carried by the whole state.\\
$K(z,w)$ & That kernel evaluated at two points.\\
$K(\cdot,z)$ & That same kernel with its second argument fixed; a section in $H$.\\
$\Sigma,\ \Sigma',\ \Sigma_n$ & A whole state, its actual successor, and its successive iterates.\\
$\operatorname{next}$ & The successor extracted from the datum's action; $\Sigma'=\operatorname{next}(\Sigma)$.\\
$A(\Sigma)$ & Admission; $A$ also denotes the admitted set.\\
$O(\Sigma,K',\Sigma')$ & The action returns $(K',\Sigma')$ at $\Sigma$; reproduction requires $K'=K$.\\
$C(K,\Sigma)$ & The realization's proper-carriage relation.\\
$H,\ X$ & The Hilbert space of sections and the evaluation-point space.\\
$V,\ L$ & The admitted boundary response and its absorber.\\
$T,\ Q,\ U(t)$ & A return operator, its generator, and a preserving flow.\\
$M_n$ & Derivative transport along the actual states $\Sigma_n$.\\
$\operatorname{Ret},\Delta$ & Exact Gram kernel return and its evaluated defect.\\
$\operatorname{SC},\ \mathbb C_Q$ & Scalar conclusions (Step 15) and their induced complex action.\\
''' +s[b:]
a=s.index(r'\labeltext{How to read formulas}')
s=s[:a]+r'''\labeltext{One object, several operations}
The datum owns $K$ and the action. Lean's \texttt{KernelRealization} connects their evaluator to the RKHS once; values and sections are derived from that connection. Its \texttt{ofKernel} constructor proves the connection when $H$ is constructed from the positive maintained kernel. For an externally supplied RKHS, the existing equality remains an explicit realization input.

The update is \texttt{ClosureProposal.successor}, extracted from the same action. Derivatives use the name $\operatorname{next}$ because they concern the update function; $\Sigma'$ names its output. The prime does not mean a second independently chosen state.

''' + s[a:]
s=s.replace('The latest proof validation completed \\texttt{lake build Drk} successfully with 3074 jobs and was recorded on 30 September 2026 UTC (29 September locally). This uses the project\'s Lean 4.29.1 toolchain and its pinned dependencies. This English-reading edition reuses that completed validation after checking the source hashes; it does not rerun unchanged Lean proofs. Existing working-tree changes are included; no commit or clean-tree status is implied.',r'This notation-and-interface revision was checked with \texttt{lake build Drk} and the complete registered example/axiom audit. It uses Lean 4.29.1 and the pinned dependencies. The embedded validation record contains the run details and exact source hashes, which the builder checks before exporting this PDF. Existing working-tree changes are included; no commit or clean-tree status is implied.')
s=s.replace('the record of the completed proof audit reused here.','the record of the completed proof audit for this revision.')
s=s.replace('the provenance of the reused build and axiom audit.','the provenance of this revision\'s build and axiom audit.')
a=s.index(r'\labeltext{What was not changed}');b=s.index(r'\clearpage',a)
s=s[:a]+r'''\labeltext{What changed}
The datum now owns its successor function. The shared \texttt{KernelRealization} records the maintained-kernel connection once, derives values and sections, and supplies a constructor for the kernel-generated RKHS. The combined recursive-return and maintained-kernel covering theorems consume this interface. The generic scalar-function action bridge remains available for explicitly computed Gram outputs.

The review consistently uses $K$, $K(z,w)$, $K(\cdot,z)$, and $\Sigma_n$. Existing theorem hypotheses retain their mathematical role: packaging a realization equality does not discharge it. Step 10 adds the proved section identities. Every displayed logic line has its English reading. These transcriptions and explanations should themselves be checked against the Lean signatures as we review.
''' +s[b:]
s=s.replace('ENGLISH READING EDITION  |  30 SEPTEMBER 2026','UNIFIED NOTATION EDITION  |  30 SEPTEMBER 2026')
s=s.replace("{len(CARDS)} numbered review steps contain 122 logic lines.","{len(CARDS)} numbered review steps contain {logic_count} logic lines.")
s=s.replace('No review item has been marked accepted, and no Lean source was changed.','One maintained kernel and one actual state history run through the review. No item has been marked accepted.')
s=s.replace('Line-by-line English readings of logical statements and proof connections; source snapshot 2026-09-30','Unified kernel and state notation, line-by-line English, and checked Lean connections; 2026-09-30')
p.write_text(s)
print('Updated builder notation, source provenance, and dynamic audit counts.')
