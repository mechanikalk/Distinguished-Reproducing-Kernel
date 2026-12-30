"""Enforce the input of polar_select as checked at 4fe8bb34e, across packages."""
import gzip
import json
import re

from check_exact_line import NS, ROOT, SAVED, require, sha

ANCHOR = NS + "polar_select"
MANIFEST = "f4e1c5b239bf00e98190afa1037fc14f9f94ac6b5c68d27dbf0fd61d11c0dbf9"
DIRECTIONS = "ac2a483cc3b064e1f94c2ddfc746007058007ea008950d7d1a456ef86055da27"
LEDGER = "21d87ae463259ef05885f438628e6138c5a20e408e5d0d79900897e3076f19a7"


def sources():
    manifest = (SAVED / "direct-sources.json").read_bytes()
    require(sha(manifest) == MANIFEST, "The locked source list changed")
    hashes = json.loads(manifest)
    hashes["Directions.lean"] = DIRECTIONS
    for name, fingerprint in hashes.items():
        require(sha((ROOT / name).read_bytes()) == fingerprint, "Changed input source " + name)
    return hashes


def closure(data, root):
    seen, todo = set(), [root]
    while todo:
        n = todo.pop()
        if n not in seen:
            require(n in data, "Missing dependency " + n)
            seen.add(n)
            todo.extend(data[n][3])
    return seen


def local_header(source, approved):
    """Check the simple import header used by new mathematical modules."""
    header, marker, _ = source.partition("set_option autoImplicit false")
    require(marker and re.fullmatch(r"(?:import [A-Za-z][A-Za-z0-9_]*\n)*\s*", header),
            "Review the mathematical import header")
    for name in re.findall(r"^import (\w+)$", header, re.M):
        require(name not in {"Mathlib", "Lean", "Std", "Init"} and name in approved,
                "Unapproved mathematical import " + name)


def no_new_foundation(data, roots):
    """Compare the general proof closure with the validated selection closure."""
    original = closure(data, ANCHOR)
    reached = set().union(*(closure(data, root) for root in roots))
    added = sorted(n for n in reached - original if not n.startswith(("Concise.", "Contact.")))
    require(not added, "Additional host declarations " + ", ".join(added[:10]))


def validate(data, binders, entries):
    """Check the exact printed input as well as the telescope and selection graph."""
    sources()
    raw = gzip.decompress((SAVED / "direct-kernel.json.gz").read_bytes())
    require(sha(raw) == LEDGER, "The locked selection ledger changed")
    rows, records, *_ = json.loads(raw)
    original = {r[0]: r for r in rows}
    inputs = next(r[1] for r in records if r[0] == ANCHOR)
    expected = closure(original, ANCHOR)
    require(len(expected) == 3266 and closure(data, ANCHOR) == expected and
            all(data[n] == original[n] for n in expected), "Changed selection dependency")
    given, sep, _ = original[ANCHOR][2].partition(" →\n    (∃ e, Q e e)")
    require(sep and given.endswith("e a))"), "Unrecognized return statement")
    prefix = " ".join(given.split()) + " → "
    require(entries, "No datum entry point specified")
    for n in entries:
        require(n in data and data[n][1] == "theorem" and binders.get(n) == inputs and
                " ".join(data[n][2].split()).startswith(prefix), "Changed input of " + n)
        require(ANCHOR in closure(data, n), "No path to selection in " + n)


def kernel_probe(entries):
    """Insert in the audit driver after replay, outside the mathematical proof."""
    names = ", ".join("`" + n for n in entries)
    return f"""
  let some anchor := input[`{ANCHOR}]? | throwError "Missing selection"
  for n in [{names}] do
    let some candidate := input[n]? | throwError "Missing entry"
    let mut want := anchor.type
    let mut got := candidate.type
    for _ in [:3] do
      unless want.isForall && got.isForall && want.binderInfo == got.binderInfo &&
          want.bindingDomain! == got.bindingDomain! do
        throwError "Changed parameter or datum"
      want := want.bindingBody!
      got := got.bindingBody!
    if got.isForall then throwError "Extra input after datum"
  IO.println "Checked the three binder domains against polar_select"
"""


def saved(package, entries):
    raw = gzip.decompress((ROOT / "verification" / package / "kernel.json.gz").read_bytes())
    rows, records, *_ = json.loads(raw)
    data = {r[0]: r for r in rows}
    validate(data, {r[0]: r[1] for r in records}, [NS + n for n in entries])
    for entry in entries:
        require(all(n.split(".")[0] != "Nat" for n in closure(data, NS + entry)),
                "Nat in the general derivation of " + entry)
    print(package, "matches the locked datum without Nat at", ", ".join(entries))


if __name__ == "__main__":
    saved("prime-selection", ["probe_selection", "prime_probe_return"])
    saved("incidence-line", ["incidence_line", "incidence_column_return", "incidence_trace_return"])
    saved("thermodynamics", ["thermal_exact", "thermal_return", "thermal_witness", "thermal_comparison",
                             "thermal_accumulation", "thermal_weights", "thermal_repetition",
                             "thermal_mode_geometry", "thermal_logarithm", "thermal_energy_laws",
                             "thermal_factor_selection", "thermal_interval_reweighting",
                             "thermal_interval_selection", "thermal_output_total",
                             "thermal_retained_evaluation", "thermal_retained_modes",
                             "thermal_contact_cooling", "thermal_coupled_return", "thermal_mass_return",
                             "thermal_density_return", "thermal_cut_return", "thermal_blank_return",
                             "thermal_saturation_return", "thermal_pool_return", "thermal_passage_return",
                             "thermal_feedback_return", "thermal_order_return", "thermal_successor_return",
                             "thermal_cell_return", "thermal_partition_return", "thermal_exchange_return",
                             "thermal_energy_precision", "thermal_paired_return",
                             "thermal_gains_return", "thermal_period_return",
                             "thermal_census_return", "thermal_census_weight",
                             "thermal_span_return", "thermal_span_reports", "thermal_dual_partition",
                             "thermal_tally_return", "thermal_resolution_return",
                             "thermal_merge_return", "thermal_four_return",
                             "thermal_window_return", "thermal_cold_law",
                             "thermal_tangent_return", "thermal_spread_return",
                             "thermal_excess_return", "thermal_return_selection"])
