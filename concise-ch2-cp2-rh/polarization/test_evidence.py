"""Check that altered inputs, broken dependency paths and circular proofs are rejected."""
import gzip
import json
from replay_polarization import NS, JOINT, SAVED, inventory, sources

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


reject("row classification used to prove diagonal detection",
       alter("polar_diagonal_hit", NS + "polar_stable"), "invokes")
reject("an assumed second-slot law used to prove the first",
       alter("polar_first", NS + "polar_second"), "invokes")
reject("full projection used to compute a mixed entry",
       alter("polar_compute", NS + "affine_axis"), "invokes")
reject("return test used to derive classification",
       alter("polar_local", NS + "stable_full_iff"), "invokes")
reject("a solution supplying its own projection",
       alter("polar_compute", JOINT + "rax_solution"), "invokes")
reject("selection in the motion proof",
       alter("polar_local_motion", NS + "pencil_select"), "invokes")
reject("missing perpendicular pair",
       alter("polar_second", NS + "polar_pair", remove=True), "Missing dependency")
reject("missing square-root calculation",
       alter("polar_distinct", NS + "pencil_square", remove=True), "Missing dependency")
reject("missing inversion of the difference",
       alter("polar_compute", NS + "polar_delta", remove=True), "Missing dependency")
reject("missing use of reconstructed comparisons",
       alter("polar_forward", NS + "polar_values", remove=True), "Missing dependency")
reject("missing support hypothesis", lambda r, b, g:
       b[NS + "polar_values"][1].pop(3), "Expected exactly row inhabitation")
reject("missing reference", lambda r, b, g:
       b[NS + "polar_values"][1].pop(-2), "Expected exactly row inhabitation")
reject("missing self-contact", lambda r, b, g:
       b[NS + "polar_values"][1].pop(), "Expected exactly row inhabitation")
reject("changed unit law", lambda r, b, g:
       b[NS + "polar_arithmetic"][1].pop(3), "Unexpected unit law")
reject("hidden projection assumption", lambda r, b, g:
       b[NS + "polar_select"][1].append(["extra", True, "forall", []]), "Unexpected local")
reject("hidden decision in equivalence", lambda r, b, g:
       b[NS + "polar_criterion"][1].append(["decision", True, "forall", []]), "Unexpected entry")
reject("a conditional model", lambda r, b, g: b[NS + "polar_closed"][1].append(
    ["extra", True, "forall", []]), "Conditional example")
reject("changed historical test", lambda r, b, g: r[NS + "affine_reduction"].__setitem__(2, "True"),
       "Earlier statement or dependency changed")
reject("missing isolated replay", lambda r, b, g: g.pop(3), "Missing isolated replay")
