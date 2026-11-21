#!/usr/bin/env python3
"""Build and audit the implemented subset; this does not certify paper coverage."""
import json
import hashlib
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "verification"
OUT.mkdir(exist_ok=True)
(OUT / "status.json").unlink(missing_ok=True)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(args, logfile):
    result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    (OUT / logfile).write_text(result.stdout)
    print(result.stdout, end="", flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    return result.stdout


sources = [ROOT / "SelbergZeta.lean", *sorted((ROOT / "SelbergZeta").glob("*.lean"))]
source_hashes = {
    str(source.relative_to(ROOT)): hashlib.sha256(source.read_bytes()).hexdigest()
    for source in sources
}
declarations = []
imports = set()
for source in sources:
    text = source.read_text()
    # All project declarations are at the top level of one named namespace per file.
    namespace = re.search(r"^namespace ([\w.]+)$", text, re.M)
    for module in re.findall(r"^import (\S+)", text, re.M):
        imports.add(module)
        if not module.startswith(("Mathlib.", "SelbergZeta.")):
            raise SystemExit(f"Unexpected import {module} in {source}")
    for kind, name in re.findall(r"^(?:noncomputable )?(def|theorem|lemma|instance) ([\w.]+)", text, re.M):
        if namespace is None:
            raise SystemExit(f"Unscoped declaration in {source}")
        declarations.append((namespace[1] + "." + name, kind))

run(["lake", "build"], "build.log")
audit_file = ROOT / "checks" / "Axioms.lean"
audit_file.write_text("import SelbergZeta\n\n" + "\n".join(
    f"#print axioms {name}" for name, _ in declarations) + "\n")
# Use Lean's own collector with one shared visited set. Running #print axioms
# independently for every root repeatedly traverses the same mathlib proof graph.
# Sharing the set computes exactly the union of those transitive closures.
union_file = ROOT / "checks" / "AxiomUnion.lean"
roots = ",\n    ".join(f"`{name}" for name, _ in declarations)
union_file.write_text("""import SelbergZeta
import Lean.Util.CollectAxioms

set_option maxHeartbeats 0

run_elab do
  let roots : Array Lean.Name := #[
    """ + roots + """\n  ]
  let env ← Lean.getEnv
  for name in roots do
    unless (env.checked.get.find? name).isSome do
      throwError "Missing audit root: {name}"
  let (_, state) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  for name in roots do
    Lean.logInfo m!"audited root: {name}"
  Lean.logInfo m!"axiom union: {state.axioms.toList}"
""")
output = run(["lake", "env", "lean", "-DwarningAsError=true", "checks/AxiomUnion.lean"], "axioms.log")
audited = re.findall(r"^audited root: (\S+)$", output, re.M)
if sorted(audited) != sorted(name for name, _ in declarations):
    raise SystemExit("Axiom report did not account for every declaration")
reports = re.findall(r"^axiom union: \[([^\]]*)\]$", output, re.M)
if len(reports) != 1:
    raise SystemExit("Expected exactly one transitive axiom-union report")
seen = {a.strip() for a in reports[0].split(",") if a.strip()}
if not seen <= ALLOWED_AXIOMS:
    raise SystemExit(f"Unapproved axioms: {seen - ALLOWED_AXIOMS}")
if sources != [ROOT / "SelbergZeta.lean", *sorted((ROOT / "SelbergZeta").glob("*.lean"))]:
    raise SystemExit("Source file set changed during verification")
for source in sources:
    if hashlib.sha256(source.read_bytes()).hexdigest() != source_hashes[str(source.relative_to(ROOT))]:
        raise SystemExit(f"Source changed during verification: {source}")
status = {
    "implemented_subset_builds": True,
    "axiom_audit_passed": True,
    "axiom_audit_method": "Lean.CollectAxioms.collect, shared transitive union over all declared roots",
    "full_paper_proved": False,
    "quotient_laplace_spectral_theory_proved": False,
    "trace_formula_proved": False,
    "zeta_continuation_proved": False,
    "zeta_zero_divisor_proved": False,
    "zeta_functional_equation_proved": False,
    "scattering_theory_proved": False,
    "arithmetic_applications_proved": False,
    "modular_eisenstein_constant_term_proved":
        "SelbergZeta.modularEisenstein_constantTerm" in audited,
    "modular_eisenstein_holomorphy_proved":
        "SelbergZeta.differentiableAt_modularEisenstein" in audited,
    "modular_scattering_simple_pole_proved":
        "SelbergZeta.modularScattering_order_one" in audited,
    "modular_scattering_order_at_half_zeta_argument_proved":
        "SelbergZeta.modularScattering_order_half_strip" in audited,
    "rh_iff_modular_scattering_poles_on_quarter_line_proved":
        "SelbergZeta.riemannHypothesis_iff_modularScattering_poles_on_quarter_line" in audited,
    "radial_height_power_multiplier_proved":
        "SelbergZeta.radial_heightPower_eigenfunction" in audited,
    "abstract_energy_spectral_theory_proved": all(name in audited for name in (
        "SelbergZeta.energyOperator_selfAdjoint",
        "SelbergZeta.energyOperator_eigenbasis",
        "SelbergZeta.energyOperator_finite_below")),
    "hyperbolic_green_identity_proved":
        "SelbergZeta.hyperbolicLaplacian_green" in audited,
    "energy_basis_centralizer_trace_proved":
        "SelbergZeta.energy_quotient_centralizer_trace" in audited,
    "coordinate_sobolev_hilbert_space_proved": all(name in audited for name in (
        "SelbergZeta.coordinateSobolev_completeSpace",
        "SelbergZeta.coordinateSobolevInclusion_injective",
        "SelbergZeta.coordinateSobolevInclusion_denseRange")),
    "quotient_energy_completion_constructed": all(name in audited for name in (
        "SelbergZeta.quotientSobolev_completeSpace",
        "SelbergZeta.quotientSobolev_norm_sq",
        "SelbergZeta.quotientSmoothJet_gradient_ae")),
    "smooth_coordinate_hessian_identity_proved":
        "SelbergZeta.coordinateLaplacian_hessian_identity" in audited,
    "smooth_coordinate_h2_estimate_proved":
        "SelbergZeta.coordinateSmooth_h2_estimate" in audited,
    "quotient_sobolev_inclusion_injective_proved":
        "SelbergZeta.quotientSobolevInclusion_injective" in audited,
    "quotient_sobolev_inclusion_dense_proved": all(name in audited for name in (
        "SelbergZeta.smoothAutomorphicPeriodization_contDiff",
        "SelbergZeta.hyperbolicQuotientSobolevInclusion_denseRange")),
    "quotient_density_scope":
        "open finite-area domains with disjoint translates for a properly discontinuous smooth action",
    "quotient_weak_laplacian_constructed": all(name in audited for name in (
        "SelbergZeta.quotientWeakLaplacian_selfAdjoint",
        "SelbergZeta.quotientWeakLaplacian_nonnegative",
        "SelbergZeta.quotientWeakLaplacian_graph_iff")),
    "euclidean_weak_h2_regularity_proved": all(name in audited for name in (
        "SelbergZeta.weakLaplacian_firstDerivative_L2",
        "SelbergZeta.weakLaplacian_secondDerivative_L2")),
    "interior_weak_h2_regularity_proved":
        "SelbergZeta.localWeakLaplacian_secondDerivative_L2" in audited,
    "localized_weak_h1_rellich_proved": all(name in audited for name in (
        "SelbergZeta.schwartzCutoff_fourier_compact",
        "SelbergZeta.weakH1_fourier_moment",
        "SelbergZeta.localized_weakH1_compact")),
    "completed_quotient_chart_restriction_proved": all(name in audited for name in (
        "SelbergZeta.quotientSobolevChart_on_core",
        "SelbergZeta.quotientSobolevChart_value",
        "SelbergZeta.quotientSobolevChart_weakDerivative")),
    "completed_quotient_chart_gradient_overlap_proved":
        "SelbergZeta.quotientChartFrame_overlap" in audited,
    "local_quotient_pde_regularity_transfers_between_covering_charts": all(name in audited for name in (
        "SelbergZeta.quotientLocalizedValue_chart_independent",
        "SelbergZeta.quotientLocalizedWeakLaplacian_secondDerivative_L2",
        "SelbergZeta.quotientWeakH2_transfer_chart",
        "SelbergZeta.quotientChartWeakLaplacian_secondDerivative_L2")),
    "local_quotient_regularity_scope":
        "local PDE derived from the global variational graph on arbitrary compact covering charts, including across identified sides",
    "global_variational_to_local_pde_proved": all(name in audited for name in (
        "SelbergZeta.quotientVariational_chart_PDE",
        "SelbergZeta.quotientWeakLaplacian_chart_PDE")),
    "quotient_sobolev_compact_embedding_proved": all(name in audited for name in (
        "SelbergZeta.quotientLocalizedValue_compact",
        "SelbergZeta.quotientLocalizedValue_recover",
        "SelbergZeta.quotientSobolevInclusion_compact")),
    "quotient_compact_embedding_scope":
        "countable properly discontinuous hyperbolic subgroup action with a relatively compact fundamental domain",
    "quotient_variational_discrete_spectrum_proved": all(name in audited for name in (
        "SelbergZeta.quotientEnergyResolvent_compact",
        "SelbergZeta.quotientWeakLaplacian_discrete_spectrum")),
    "quotient_elliptic_regularity_proved": all(name in audited for name in (
        "SelbergZeta.quotientVariational_chart_weakH2",
        "SelbergZeta.quotientWeakLaplacian_chart_weakH2")),
    "quotient_eigenfunction_all_local_sobolev_orders_proved":
        "SelbergZeta.quotientWeakEigenfunction_local_all_orders" in audited,
    "weak_sobolev_smooth_representative_proved":
        "SelbergZeta.weakSobolev_all_smooth_representative" in audited,
    "quotient_smooth_eigenfunction_representatives_proved": all(name in audited for name in (
        "SelbergZeta.smooth_automorphic_representative_invariant",
        "SelbergZeta.quotientWeakEigenfunction_smooth_representative")),
    "quotient_smooth_eigenbasis_proved":
        "SelbergZeta.quotientWeakLaplacian_smooth_eigenbasis" in audited,
    "quotient_smooth_eigenbasis_scope":
        "countable properly discontinuous hyperbolic subgroup with a relatively compact open finite-area fundamental domain and disjoint translates; smooth representatives of the variational eigenbasis, with the local coordinate PDE proved distributionally",
    "declaration_count": len(declarations),
    "theorem_count": sum(kind in ("theorem", "lemma") for _, kind in declarations),
    "axioms": sorted(seen),
    "imports": sorted(imports),
    "declarations": [name for name, _ in declarations],
    "source_sha256": source_hashes,
}
(OUT / "status.json").write_text(json.dumps(status, indent=2) + "\n")
print(f"Verified {len(declarations)} declarations; full paper remains incomplete.")
