"""Check that altered inputs, broken dependency paths and circular proofs are rejected."""
import gzip
import json
from replay_pencil import NS, JOINT, SAVED, inventory, sources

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


reject("a row decision used to recover the unit",
       alter("pencil_level_one", NS + "pencil_reference"), "invokes")
reject("global classification supplying the inverse",
       alter("pencil_inverse", NS + "pencil_support"), "invokes")
reject("a selected solution supplying motion",
       alter("pencil_motion", JOINT + "rax_solution"), "invokes")
reject("the converse used for forward recovery",
       alter("pencil_forward", NS + "pencil_reverse"), "invokes")
reject("the second row supplied without a derivation",
       alter("pencil_all", NS + "pencil_second", remove=True), "Missing dependency")
reject("the scalar laws without composition",
       alter("pencil_entry_laws", NS + "pencil_compose", remove=True), "Missing dependency")
reject("an additional mark for selection", lambda r, b, g:
       b[NS + "pencil_select"][1].append(["mark", True, "forall", []]), "Selection changed")
reject("a hidden decision in all three weak theorems", lambda r, b, g:
       [b[NS + n][1].append(["support", True, "forall", []])
        for n in ("pencil_entry_laws", "pencil_criterion", "pencil_measure")], "Unexpected entry assumptions")
reject("a conditional example", lambda r, b, g: b[NS + "pencil_entry_closed"][1].append(
    ["extra", True, "forall", []]), "Conditional example")
reject("a changed earlier criterion", lambda r, b, g: r[NS + "entry_criterion"].__setitem__(2, "True"),
       "Earlier statement or dependency changed")
reject("a missing isolated replay", lambda r, b, g: g.pop(3), "Missing isolated replay")
