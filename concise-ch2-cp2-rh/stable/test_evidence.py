"""Check that altered inputs, broken dependency paths and circular proofs are rejected."""
import gzip
import json
from replay_stable import NS, JOINT, SAVED, inventory, sources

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



reject("a decision supplying geometry under the entry equations",
       alter("stable_entry_laws", NS + "pencil_reference"), "invokes")
reject("the earlier axis test used for transverse separation",
       alter("stable_separation", NS + "pencil_separate"), "invokes")
reject("comparison return used in the first equation alone",
       alter("stable_row", NS + "SameViews"), "invokes")
reject("a motion used to settle the comparison",
       alter("stable_full_read", NS + "directional_motion"), "invokes")
reject("a selected solution supplying the old tests and motions",
       alter("stable_before_selection", JOINT + "rax_solution"), "invokes")
reject("the historical converse used for forward recovery",
       alter("stable_before_selection", NS + "december_same_tables"), "invokes")
reject("a missing geometric projection argument",
       alter("stable_unit_side", NS + "stable_rectangle", remove=True), "Missing dependency")
reject("a missing December equivalence",
       alter("stable_december_iff", NS + "december_same_tables", remove=True), "Missing dependency")
reject("a motion premise", lambda r, b, g:
       b[NS + "stable_before_selection"][1].append(["step", True, "forall", []]), "Selection changed")
reject("a hidden comparison decision", lambda r, b, g:
       b[NS + "stable_entry_laws"][1].append(["decision", True, "forall", []]), "Unexpected entry")
reject("a conditional equivalence", lambda r, b, g: b[NS + "stable_full_iff"][1].append(
    ["extra", True, "forall", []]), "Conditional equivalence")
reject("a changed earlier criterion", lambda r, b, g: r[NS + "pencil_motion"].__setitem__(2, "True"),
       "Earlier statement or dependency changed")
reject("a missing isolated replay", lambda r, b, g: g.pop(3), "Missing isolated replay")
