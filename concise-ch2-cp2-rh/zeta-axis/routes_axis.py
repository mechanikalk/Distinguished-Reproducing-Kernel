"""Trace actual kernel dependencies from the entry and the closed example."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

from replay_axis import AXIS
from trace_audit import NS, require, sources
from routes import routes


def report(audit, direct):
    saved = Path(__file__).resolve().parents[1] / "verification" / audit.package
    raw = gzip.decompress((saved / "kernel.json.gz").read_bytes())
    totals = json.loads((saved / "totals.json").read_bytes())
    hashes, names = sources(audit)
    require(hashlib.sha256(raw).hexdigest() == totals["kernel_sha256"]
            and hashes == totals["source_sha256"], "Stale replay")
    rows, statements, _, _, _ = json.loads(raw)
    data = {r[0]: r for r in rows}
    binders = {n: args for n, args, _ in statements}
    entry, model = NS + audit.entry, NS + audit.model
    path = routes(data, model)
    forward = routes(data, entry)
    require(model not in forward and entry in path, "Check the order of the model and the proof")
    witness = {n for n, f in names.items() if f in audit.model_modules}
    require(set(names) <= path.keys() and set(names) - forward.keys() == witness | {model}, "Unexpected declaration outside the general result")
    require(not binders[model] and binders[entry] == binders[NS + "polar_select"], "Different inputs")

    # Distinguish the use of a theorem in a proof from mere transitive reachability.
    for caller, refs in direct.items():
        _, _, _, used, in_type = data[NS + caller]
        require(refs <= {n.split(".")[-1] for n in set(used) - set(in_type)},
                "Missing direct proof reference in " + caller)
    fold = {n.split(".")[-1] for n in routes(data, NS + "AxisSection")}
    require("CountAt" not in fold and "Nat" not in fold, "An external index entered the internal fold")
    output = ["scope\ttheorems\tno_outer_binders\tparameters_only\twith_proposition_binders"]
    for label, pool in [("full replay", data), (audit.model, path), (audit.entry, forward),
                        (audit.package, names)]:
        args = [binders[n] for n in pool if n in binders]
        closed = sum(not a for a in args)
        conditional = sum(any(b[1] for b in a) for a in args)
        output.append(f"{label}\t{len(args)}\t{closed}\t{len(args)-closed-conditional}\t{conditional}")
    lines = ["declaration\tkind\tmodule\touter_proposition_binders\tshortest_dependency_path_from_model"]
    for n in sorted(names):
        props = ", ".join(b[0] for b in binders.get(n, []) if b[1])
        chain = " > ".join(item.removeprefix(NS) for item in path[n])
        lines.append("\t".join([n.removeprefix(NS), data[n][1], names[n], props, chain]))
    return {"scope.tsv": "\n".join(output) + "\n", "routes.tsv": "\n".join(lines) + "\n"}


def run_routes(audit, direct):
    saved = Path(__file__).resolve().parents[1] / "verification" / audit.package
    require(sys.argv[1:] in ([], ["--inventory"]), "Expected --inventory or no arguments")
    files = report(audit, direct)
    for file, text in files.items():
        if sys.argv[1:]:
            require((saved / file).read_text() == text, "Stale " + file)
        else:
            (saved / file).write_text(text)
    print(files["scope.tsv"], end="")


if __name__ == "__main__":
    run_routes(AXIS, {
        "zeta_diagonal": {"zeta_square", "hs_pair_product", "ap_unique", "zeta_mul"},
        "zeta_section": {"zeta_diagonal", "zeta_index", "ac_total"},
        "zeta_solution": {"zeta_axis", "zeta_section", "zeta_index", "zeta_total"},
        "zeta_return": {"polar_select", "polar_recover", "zeta_solution", "zeta_face", "hs_member_rule"},
        "zeta_model": {"zeta_return", "hs_model_base", "hs_constructed_closure", "axisread_level", "polar_recover", "hs_member_read"}
    })
