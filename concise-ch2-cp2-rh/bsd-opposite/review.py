"""Index places where both tests occur in the recorded statements.

This reads the saved inventory. It cannot prove non-derivability or decide
whether two implications compose. Inspect the reported Lean statements.
"""

import gzip
import json

from check_opposite import NS, SAVED, require, sha


def review():
    raw = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
    summary = json.loads((SAVED / "summary.json").read_text())
    require(sha(raw) == summary["kernel_sha256"], "Unexpected kernel inventory")
    rows = json.loads(raw)[0]
    # Follow the type of a theorem, never the dependencies of its proof.
    direct = {r[0]: set(r[4] if r[1] == "theorem" else r[3]) for r in rows}
    definitions = {r[0] for r in rows if r[1] == "definition"}

    def expand(name):
        visited, todo = set(), list(direct[name])
        while todo:
            item = todo.pop()
            if item in visited:
                continue
            visited.add(item)
            if item in definitions:
                todo.extend(direct[item])
        return visited

    arithmetic = {NS + "BUIndependent", NS + "BUAdvance"}
    growth = {NS + "BOThin", NS + "BOFades"}
    joint = set()
    for key in direct:
        uses = expand(key)
        if arithmetic & uses and growth & uses:
            joint.add(key)
    first = {key for key in joint if not direct[key] & joint}
    print(len(rows), "declarations,", len(joint), "joint occurrences")
    for kind in ("definition", "theorem"):
        print(kind, *sorted(r[0].removeprefix(NS) for r in rows if r[0] in first and r[1] == kind))
    for key, kind, statement, *_ in rows:
        if kind == "theorem" and NS + "BUBSD" in direct[key]:
            text = " ".join(statement.split())
            print(key.removeprefix(NS), text[text.index("BUBSD"):].split(",", 1)[0])


if __name__ == "__main__":
    review()
