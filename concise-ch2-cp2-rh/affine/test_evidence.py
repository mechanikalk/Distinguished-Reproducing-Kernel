"""Check that altered inputs, broken dependency paths and circular proofs are rejected."""
import gzip
import json
from replay_affine import NS, JOINT, SAVED, inventory, sources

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




reject("classification used to exchange collinear points",
       alter("affine_collinear", NS + "pencil_axis"), "invokes")
reject("full comparisons supplying arithmetic",
       alter("affine_arithmetic", NS + "stable_full_read"), "invokes")
reject("unit projection supplying the group law",
       alter("affine_arithmetic", NS + "affine_axis"), "invokes")
reject("a later motion used for the forward proof",
       alter("affine_full_group", NS + "directional_motion"), "invokes")
reject("multiplication used in the cover of a difference",
       alter("affine_cover_difference", NS + "SameViews"), "invokes")
reject("a solution supplying its input",
       alter("affine_reduction", JOINT + "rax_solution"), "invokes")
reject("a missing collinear argument",
       alter("affine_exchange", NS + "affine_collinear", remove=True), "Missing dependency")
reject("a missing scalar action",
       alter("affine_entry_laws", NS + "affine_distribute", remove=True), "Missing dependency")
reject("a hidden step in the group law", lambda r, b, g:
       b[NS + "affine_full_group"][1].append(["motion", True, "forall", []]), "Unexpected full")
reject("a hidden decision", lambda r, b, g:
       b[NS + "affine_entry_laws"][1].append(["decision", True, "forall", []]), "Unexpected entry")
reject("an omitted unit hypothesis", lambda r, b, g:
       b[NS + "affine_arithmetic"][1].pop(), "Expected one explicit unit law")
reject("a conditional model", lambda r, b, g: b[NS + "affine_closed"][1].append(
    ["extra", True, "forall", []]), "Conditional example")
reject("a changed historical test", lambda r, b, g: r[NS + "stable_full_iff"].__setitem__(2, "True"),
       "Earlier statement or dependency changed")
reject("a missing isolated replay", lambda r, b, g: g.pop(3), "Missing isolated replay")
