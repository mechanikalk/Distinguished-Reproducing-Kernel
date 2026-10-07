from pathlib import Path
import hashlib,json,re
here=Path('output/pdf/lean-review-guide')
p=here/'review_content.py'
s=p.read_text()
s=s.replace('The intended spatial measure still needs to be identified.', 'Step 37 proves preservation of a fixed kernel-weighted metric measure through the actual return. Its identification with the intended spatial measure still needs to be established.')
s=s.replace('This is stationarity of the returned kernel', 'This is stationarity of the returned kernel')
# Retain original step numbers; add one connection after Step 36.
s += r'''

card('Exact return, whole-state metric, and measure',
[('KernelGeometryMeasure', 'maintained_kernel_return'), ('KernelGeometryMeasure', 'admitted_iterate_val'), ('KernelGeometryMeasure', 'state_eq_of_section_eq'), ('KernelGeometryMeasure', 'recursive_maintained_geometry'), ('KernelGeometryMeasure', 'scale_eq_one_after_measure_transport')],
r"""Connect internal carriage to exact comparisons on the whole admitted-state domain, then preserve its metric and a fixed measure through the actual recursive return. This uses the existing successor and maintained kernel. It does not introduce another state or require the successor to equal its input.""",
r"""The existing branch, internal-kernel projection, scalar conclusions and realization. On the admitted states, verify $K(\cdot,\operatorname{next}\Sigma)=T K(\cdot,\Sigma)$ for the same two-term return, and the full metric readout of Step 26. Use the metric's Borel structure, a fixed exponent $d$, and a measurable fixed weight $\rho(K(\Sigma,\Sigma))$. All state variables below are admitted; $n\in\mathbb N$. For 37.7, require a nonzero evaluated kernel and $c\ne0$; $\operatorname{Rep}$ includes integrability and exact integral reproduction.""",
r"""\begin{gathered}
\forall n,\Sigma,\Theta\quad K(\operatorname{next}^{n}\Sigma,\operatorname{next}^{n}\Theta)=K(\Sigma,\Theta),\\
\forall n\quad[\operatorname{Isom}(\operatorname{next}^{n})\land\operatorname{Onto}(\operatorname{next}^{n})],\\
\forall\Sigma,\Theta\quad[K(\cdot,\Sigma)=K(\cdot,\Theta)\Rightarrow\Sigma=\Theta],\\
\mu(B):=\int_B \rho(K(\Sigma,\Sigma))\,d\mathcal H^{d}(\Sigma),\\
\forall n,B\quad[\operatorname{Meas}(B)\Rightarrow\mu((\operatorname{next}^{n})^{-1}(B))=\mu(B)],\\
\forall n,\Sigma\quad[\pi_K(\Sigma_n)=K\land O(\Sigma_n,K,\Sigma_{n+1})],\\
\operatorname{Rep}(\mu,K)\land\operatorname{Rep}((\operatorname{next}^{n})_*\mu,cK)\Rightarrow c=1.
\end{gathered}""",
r"""The scalar-return theorem and section/action formula preserve the same kernel comparisons. Iteration preserves them at every actual state. The fixed readout gives an isometry; admitted predecessors give onto-ness. Onto isometries preserve Hausdorff measure, and exact diagonal return preserves the fixed weight. Identical sections give zero whole-state distance, hence equal states. The existing internal carriage and pair-output theorems follow the same orbit. Finally, the transported measure equals the original measure, so Step 11 excludes nontrivial scalar repair.""",
r"""No independent isometry or measure-preservation premise is added. The section/action formula and full whole-state metric readout remain explicit realization evidence; extracting a stored kernel alone does not prove them. The prescription $\mu$ is fixed, with no later normalization adjustment. Identifying it with the manuscript's measure and proving reproduction under it remain open. In particular, this does not identify Hausdorff measure with the thermodynamic density. The concrete reflection check changes the state and preserves a nonconstant kernel-derived weight. This is a preservation bridge, not a completed CH$^2$ selection theorem.""",
r"""Which existing formula identifies this preserved measure with the measure prescribed by the intended DRK realization?""")
'''
s=s.replace('The structural projection agreement is explicit; no symmetry or state-fixedness field has been added to the datum.', 'The structural projection agreement is explicit; no symmetry or state-fixedness field has been added to the datum. This step concerns the internal kernel geometry. Step 37 addresses comparisons on the whole admitted-state domain using its full metric readout.')
p.write_text(s)
p=here/'review_english.py'
s=p.read_text()
marker='}\n\n\ndef attach_english(cards):'
assert marker in s
s=s.replace(marker,r'''37: [
    r"At every actual recursive stage, evaluating the same maintained kernel on any two returned admitted states gives exactly its original value on those states. No scalar multiple replaces the kernel.",
    r"Every iterate of the same successor preserves distances on the admitted states and maps onto that same domain. Predecessors supply onto-ness.",
    r"Under the full whole-state metric readout stated above, two admitted states with identical kernel sections are equal. This does not say that a state and its successor have identical sections.",
    r"Define the measure by weighting the metric's Hausdorff measure with the fixed function of the same kernel diagonal. The exponent and weight stay fixed at every return.",
    r"At every iterate and for every measurable set, the set and its inverse image under that iterate have equal measure. This is the derived measure-preservation statement.",
    r"At every stage, the internal kernel is still the maintained kernel, and the actual action returns it together with the next admitted whole state. The whole state may change.",
    r"With the nonzero conditions and integrability stated above, if the kernel reproduces under the original measure and its scalar multiple reproduces under the transported measure, that scalar must be one.",
],
}


def attach_english(cards):''')
p.write_text(s)
p=here/'build_review.py'
s=p.read_text()
s=s.replace("'review_revision': 'Step 05 derives regularity from the verified actual return formula'", "'review_revision': 'Step 37 connects exact kernel return, whole-state metric and a fixed measure'")
s=s.replace("'proof_validation_reused': True", "'proof_validation_reused': True")
s=s.replace('This edition connects Step 05 directly to the verified local return formula. Lean derives the actual successor\'s derivative and supplies it to the existing recursive transport theorem, without a separate differentiability input. The formula remains an explicit realization obligation; abstract recursive closure alone has not been shown to supply it. The same admission predicate from Step 02, the earlier closure consolidation and all 36 step numbers are retained.', r'''This edition adds Step 37: exact comparisons of the same kernel preserve the whole admitted-state metric and a fixed kernel-weighted measure at every actual return. Measure preservation is proved, while the section/action and metric realization formulas remain explicit. The intended manuscript measure still needs to be identified with this prescription. Steps 01--36 retain their numbering and the earlier derived-regularity connection.''')
s=s.replace("(35,36,'New connections: tangent algebra and internal kernel symmetry')", "(35,37,'New connections: tangent algebra, internal kernel, metric and measure')")
s=s.replace('if i in (17, 35, 36) and line_number == 4:', 'if i in (17, 35, 36, 37) and line_number == 4:')
s=s.replace('This edition adds two proof connections in \\texttt{KernelGeometryBridge.lean}: the actual derivative from the local two-term formula, and its direct use in recursive admitted transport. No data structure, state type or datum assumption is added. A fresh full-library build and all three affected check files pass with warnings treated as errors. The other 20 check records are reused after verifying their source hashes and unchanged local import dependencies. The embedded record distinguishes these reused checks from the fresh build and targeted audit.', r'''This edition includes ten new theorems in \texttt{KernelGeometryMeasure.lean}. They connect exact kernel comparisons, the existing whole-state metric readout, actual recursion and preservation of a fixed kernel-weighted Hausdorff measure. No data structure, state type, datum field or custom axiom was added. The completed full \texttt{make check} run passed with warnings treated as errors: 3,085 build jobs and every registered check file rerun. No prior check result was substituted into that run. This PDF reuses that completed validation after checking current source hashes.''')
s=s.replace('source hashes and provenance of the full build, audit and targeted refresh.', 'source hashes and provenance of the completed full build and full audit.')
start=s.index('FOL 05.3 now states the calculated derivative')
end=s.index('\\clearpage\n\\pagetitle{Module coverage: DRK}',start)
s=s[:start]+r'''Step 37 adds exact comparison, metric and measure preservation along the existing actual orbit, with an English reading after each FOL line. It also records the whole-state faithfulness consequence and the connection to the fixed-measure no-rescaling result. The section/action formula, whole-state metric readout and intended measure identification remain visible.

The reflection test changes the state while preserving a nonconstant kernel-derived weight. All 76 imported source files and three publication checksums matched. Exact checks also passed for 461 monomial moments, five metric determinants, five pair-invariance tests, nine matrices, 45 Jacobians and 225 kernel pairs. These checks do not complete intrinsic realization or CH$^2$ uniqueness.
'''+s[end:]
s=s.replace('DERIVED REGULARITY  |  30 SEPTEMBER 2026','KERNEL, METRIC, MEASURE  |  30 SEPTEMBER 2026')
s=s.replace('The final pages separate supporting calculations and older alternatives from the main chain. They record which connections are already proved and which realization identifications still need to be matched to a theorem.', 'The new final review step connects exact kernel return to preservation of the whole-state metric and a fixed measure. It keeps the remaining measure identification explicit and allows the state to evolve.')
p.write_text(s)
validation=json.loads(Path('checks/kernel-metric-measure-verification.json').read_text())
log=Path(validation['make_check_log']['path'])
assert hashlib.sha256(log.read_bytes()).hexdigest()==validation['make_check_log']['sha256']
for file,sha in validation['source_hashes'].items():
 assert hashlib.sha256(Path(file).read_bytes()).hexdigest()==sha,file
for check in validation['audit']['checks']:
 assert hashlib.sha256(Path(check['path']).read_bytes()).hexdigest()==check['sha256'],check['path']
validation['audit']['check_files']=validation['audit']['files']
validation['audit']['axiom_reports']=validation['audit']['reports']
validation['pdf']='Updated review PDF consumes this completed validation; no Lean source changed during PDF authoring.'
validation['validation_origin']='checks/kernel-metric-measure-verification.json'
(here/'proof-validation.json').write_text(json.dumps(validation,indent=2)+'\n')
(here/'axiom-audit.txt').write_text('\n'.join(line for line in log.read_text().splitlines() if 'examples passed;' in line)+'\n')
