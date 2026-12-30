"""Check that altered inputs, broken dependency paths and circular proofs are rejected."""
import gzip
import json
from replay_overlap import NS, JOINT, SAVED, inventory, sources

files, names = sources()
raw = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
inventory(raw, files, names)


def reject(label, change, error):
    rows, records, groups, extra, count = json.loads(raw)
    row = {r[0]: r for r in rows}
    record = {r[0]: r for r in records}
    change(row, record, groups)
    changed = json.dumps([rows, records, groups, extra, count]).encode()
    try:
        inventory(changed, files, names)
    except ValueError as exc:
        if error not in str(exc):
            raise
        print("Rejected", label)
        return
    raise AssertionError("Accepted " + label)


def alter(key, dependency, *, remove=False):
    def edit(row, record, groups):
        deps = row[NS + key][3]
        if remove:
            deps.remove(dependency)
        else:
            deps.append(dependency)
        for group in groups:
            seen, todo = set(), [NS + group[0]]
            while todo:
                n = todo.pop()
                if n not in seen:
                    seen.add(n)
                    todo.extend(row[n][3])
            group[1:3] = [len(seen), len(seen & record.keys())]
    return edit


reject("the family as a premise for recognition",
       alter("projection_point", NS + "SameViews"), "invokes")
reject("a unit decision used to propagate entries",
       alter("overlap_propagate", NS + "overlap_decide"), "invokes")
reject("the solution used to supply motion", alter("overlap_motion", JOINT + "rax_solution"), "invokes")
reject("propagation removed from the entry argument",
       alter("entry_consequences", NS + "overlap_propagate", remove=True), "Missing dependency")
reject("an extra assumption on selection", lambda r, b, g:
       b[NS + "overlap_select"][1].append(["motion", True, "forall", []]), "Selection changed")
reject("silence assumed at both entry theorems", lambda r, b, g:
       [b[NS + n][1].append(["support", True, "forall", []])
        for n in ("entry_consequences", "entry_criterion")], "Unexpected entry assumptions")
reject("a conditional example", lambda r, b, g: b[NS + "entry_closed"][1].append(
    ["extra", True, "forall", []]), "Conditional example")
reject("changed earlier test", lambda r, b, g: r[NS + "december_same_tables"].__setitem__(2, "True"),
       "Earlier statement or dependency changed")
reject("missing separate replay", lambda r, b, g: g.pop(3), "Missing isolated replay")
