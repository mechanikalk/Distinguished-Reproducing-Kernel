"""Check the complete replay against the saved axisread library and list new inputs."""
import argparse
import csv
import gzip
import hashlib
import io
import json
from pathlib import Path

from replay_opposed import HERE, ROOT, OUT, NS, PROOFS, digest, sources

EVIDENCE = ROOT / "verification/opposed"
PRIOR = ROOT / "verification/axisread/kernel.json.gz"
OLD_DIGEST = "7bfa5249a43e1ab075c01a1927a740f56bf8e63bef2883765aec0a5063dfcf88"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def table(data):
    stream = io.StringIO()
    csv.writer(stream, delimiter="\t", lineterminator="\n").writerows(data)
    return stream.getvalue().encode()


def indexed(rows):
    data = {row[0]: row for row in rows}
    require(len(data) == len(rows), "Duplicate entry")
    return data


def closure(data, roots):
    todo = list(roots)
    seen = set()
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        todo.extend(data[n][3])
    return seen


def report(raw):
    previous = gzip.decompress(PRIOR.read_bytes())
    require(hashlib.sha256(previous).hexdigest() == OLD_DIGEST, "Changed earlier proof ledger")
    before, arguments, *_ = json.loads(previous)
    rows, records, groups, extra, count = json.loads(raw)
    data, binders = indexed(rows), indexed(records)
    require(all(data[r[0]] == r for r in before), "Changed earlier statement")
    require(all(binders[r[0]] == r for r in arguments), "Changed earlier inputs")
    old = set(indexed(before))
    locations = sources()
    new = {NS + n for n in locations}
    proof_names = {n for n, k, *_ in rows if k == "theorem"}
    require(proof_names - old == new and not new & old, "Wrong theorem inventory")
    require(set(binders) == proof_names and len(proof_names) == count, "Unrecorded theorem")
    require(all(k in ("definition", "theorem", "constructor", "inductive", "recursor")
                and not n.startswith(("Mathlib", "Drk")) and n != "sorryAx" for n, k, *_ in rows),
            "Unexpected kernel dependency")
    helpers = set(data) - old - new
    require(all(data[n][1] == "definition" and n.split(".match_")[0] in new and ".match_" in n
                for n in helpers), "Unexpected mathematical definitions")
    require([r[0] for r in groups] == list(locations), "Missing group")
    inventory = [["theorem", "file", "line", "proof binders", "immediate new dependencies",
                  "declarations", "theorems", "extra recursors"]]
    statements = [["theorem", "checked statement"]]
    math = {"Contact.Row", "Contact.A", "Contact.Agree", "Concise.NativeIncidencePlane.Origin",
            NS+"PairLink", "Contact.Motion", "Contact.Paired"}
    direct = {"Contact.Agree", "Concise.NativeIncidencePlane.Origin", NS+"PairLink", "Contact.Paired"}
    logic = {"Iff", "And", "Or", "Not", "False", "Exists", "Eq"}
    logic.update({"And.intro", "Exists.intro", "Iff.intro", "Or.inl", "Or.inr"})
    named = [["definition", "use", "direct dependencies"]]
    for name in sorted(math):
        named.append([name.removeprefix(NS), "direct" if name in direct else "expanded",
                      ", ".join(n.removeprefix(NS) for n in data[name][3] if n in math) or "-"])
    for label, total, thms, recs in groups:
        key = NS + label
        seen = closure(data, [key])
        short = {n.split(".")[-1] for n in seen}
        require(total == len(seen) and thms == len(seen & proof_names) and 0 <= recs <= extra,
                "Wrong dependency count for " + label)
        if label in {"opposed_split", "opposed_forward", "opposed_inputs", "opposed_action",
                     "opposed_one", "opposed_unique", "opposed_select"}:
            h, = [constants for name, p, _, constants in binders[key][1] if p and name == "h"]
            used = set(h) - logic
            require(used == direct, "Changed equation " + label)
            require(closure(data, used) - logic == math, "Changed definition dependencies")
        if label in {"opposed_inputs", "opposed_forward", "opposed_split", "opposed_exchange",
                     "opposed_preserve", "opposed_one", "opposed_action", "opposed_unique"}:
            excluded = {"rax_solution", "hs_member", "datum", "rw_marked", "sgl_frame",
                        "IntrinsicSum", "axisread_select", "axisread_exists", "axisread_criterion",
                        "axisread_necessary", "opposed_all", "opposed_equivalent", "opposed_backward",
                        "normalize_criterion", "recovery_tests", "hs_perp_motion"}
            if label != "opposed_inputs":
                excluded.update({"LocalStep", "PathTurn", "Normalizes"})
            require(not excluded & short, f"Downstream dependency in {label} {excluded & short}")
        if label == "opposed_inputs":
            require({"opposed_blank", "opposed_exchange", "opposed_forward", "axisread_inputs"} <= short,
                    "Missing forward proof")
        if label == "opposed_select":
            require({"opposed_forward", "axisread_select", "opposed_all", "hs_member_rule"} <= short,
                    "Missing selection or readback")
        args = [name for name, is_proof, _, _ in binders[key][1] if is_proof]
        if label in {"opposed_split", "opposed_forward", "opposed_inputs", "opposed_select"}:
            require(args == ["h"], "Extra premise at " + label)
        if label in {"opposed_equivalent", "opposed_contacts", "opposed_exists", "checkpoint_same_unit"}:
            require(not args, "Extra premise at " + label)
        local = [n.removeprefix(NS) for n in data[key][3] if n in new]
        inventory.append([label, *locations[label], ", ".join(args) or "-", ", ".join(local) or "-",
                          total, thms, recs])
        statements.append([label, data[key][2]])
    summary = dict(prior=OLD_DIGEST, kernel=hashlib.sha256(raw).hexdigest(), declarations=len(rows),
                   generated_recursors=extra, recorded_theorems=count, new_theorems=len(new),
                   new_opposed=sum(s.startswith("opposed_") for s in locations),
                   generated_helpers=sorted(n.removeprefix(NS) for n in helpers),
                   files={str(f.relative_to(ROOT)): digest(f) for f in
                          [*PROOFS, HERE/"replay_opposed.py", HERE/"test_opposed.py", Path(__file__).resolve()]})
    return {"inventory.tsv": table(inventory), "statements.tsv": table(statements),
            "criterion.tsv": table(named), "totals.json": (json.dumps(summary, indent=2)+"\n").encode()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--refresh", action="store_true", help="use the new replay and save evidence")
    mode.add_argument("--compare", action="store_true", help="compare the fresh replay with the saved ledger")
    args = parser.parse_args()
    kernel = EVIDENCE / "kernel.json.gz"
    raw = OUT.read_bytes() if args.refresh or args.compare else gzip.decompress(kernel.read_bytes())
    outputs = report(raw)
    if args.refresh:
        EVIDENCE.mkdir(parents=True, exist_ok=True)
        kernel.write_bytes(gzip.compress(raw, mtime=0))
        for name, contents in outputs.items():
            (EVIDENCE/name).write_bytes(contents)
    require(gzip.decompress(kernel.read_bytes()) == raw, "Changed replay file")
    for name, contents in outputs.items():
        require((EVIDENCE/name).read_bytes() == contents, "Stale file " + name)
    print("Verified the combined inventory, seven input definitions and forward proof dependencies.")


if __name__ == "__main__":
    main()
