"""Trace actual kernel dependencies from the entry and the closed example."""
from collections import deque
import gzip
import hashlib
import json
from pathlib import Path
import sys

from replay_powers import POWERS
from trace_audit import NS, require, sources

HERE = Path(__file__).resolve().parent
SAVED = HERE.parent / "verification" / POWERS.package


def routes(data, start):
    paths = {start: [start]}
    queue = deque([start])
    while queue:
        n = queue.popleft()
        for dep in sorted(data[n][3]):
            if dep not in paths:
                paths[dep] = paths[n] + [dep]
                queue.append(dep)
    return paths


def report():
    raw = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
    totals = json.loads((SAVED / "totals.json").read_bytes())
    hashes, names = sources(POWERS)
    require(hashlib.sha256(raw).hexdigest() == totals["kernel_sha256"]
            and hashes == totals["source_sha256"], "Stale replay")
    rows, statements, _, _, _ = json.loads(raw)
    data = {r[0]: r for r in rows}
    binders = {n: args for n, args, _ in statements}
    entry, model = NS + POWERS.entry, NS + POWERS.model
    path = routes(data, model)
    forward = routes(data, entry)
    require(model not in forward and entry in path, "Check the order of the model and the proof")
    witness = {n for n, f in names.items() if f in POWERS.model_modules}
    require(set(names) <= path.keys() and set(names) - forward.keys() == witness | {model}, "Unexpected declaration outside the general result")
    require(not binders[model] and binders[entry] == binders[NS + "polar_select"], "Different inputs")

    # Distinguish the use of a theorem in a proof from mere transitive reachability.
    for caller, refs in {
        "powers_return": {"polar_select", "polar_recover", "powers_solution", "powers_face", "hs_member_rule"},
        "powers_face": {"hs_both_inputs", "axisread_level", "unitrow_readback", "polar_recover",
                        "powers_solution", "hs_member_rule"},
        "powers_model": {"approach_witness", "approach_every", "polar_recover", "powers_return"},
        "approach_witness": {"hs_model_base", "hs_constructed_closure", "axisread_level", "approach_cofinal"}
    }.items():
        _, _, _, used, in_type = data[NS + caller]
        require(refs <= {n.split(".")[-1] for n in set(used) - set(in_type)},
                "Missing direct proof reference in " + caller)
    band = {n.split(".")[-1] for n in routes(data, NS + "PrimeBand")}
    require(not band & {"Critical", "PathTrace", "TraceDecay", "TraceApproach", "PowerApproximation"},
            "Unexpected conclusion in the adjoint test")

    output = ["scope\ttheorems\tno_outer_binders\tparameters_only\twith_proposition_binders"]
    for label, pool in [("full replay", data), (POWERS.model, path), (POWERS.entry, forward),
                        ("trace-powers", names)]:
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


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--inventory"]), "Expected --inventory or no arguments")
    files = report()
    for file, text in files.items():
        if sys.argv[1:]:
            require((SAVED / file).read_text() == text, "Stale " + file)
        else:
            (SAVED / file).write_text(text)
    print(files["scope.tsv"], end="")
