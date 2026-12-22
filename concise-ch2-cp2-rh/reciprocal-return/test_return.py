"""Negative controls for the recorded proof and its boundaries."""
import copy
import json
import check_return as rr


def reject(label, check):
    try:
        check()
    except ValueError as err:
        print("Rejected", label, "-", err)
        return
    raise AssertionError("Control accepted: " + label)


def main():
    files, external = rr.sources(["RRModel"])
    names = rr.declarations(files)
    raw = rr.load_saved(files, external, names)
    rows, records, *_ = json.loads(raw)
    data = {r[0]:r for r in rows}
    binders = {r[0]:r[1] for r in records}
    rr.lock.validate(data, binders, rr.PUBLIC)
    for entry in rr.PUBLIC:
        extra = dict(binders)
        extra[entry] = [*binders[entry], binders[entry][-1]]
        reject("extra premise at " + entry[len(rr.NS):],
               lambda: rr.lock.validate(data, extra, rr.PUBLIC))
    altered = dict(data)
    altered[rr.lock.ANCHOR] = copy.deepcopy(data[rr.lock.ANCHOR])
    altered[rr.lock.ANCHOR][2] += " changed"
    reject("altered upstream selection", lambda: rr.lock.validate(altered, binders, rr.PUBLIC))
    reject("unapproved import", lambda: rr.lock.local_header(
        "import Mathlib\nset_option autoImplicit false", rr.UPSTREAM))
    literal = rr.NS + "RRRaw"
    modified = dict(data)
    modified[literal] = copy.deepcopy(data[literal])
    modified[literal][3].append(rr.NS + "RRInitial")
    reject("arithmetic hidden in the contact test", lambda: rr.boundary(modified, names))
    for theorem, extra, label in [
            ("RRStepView", "RRNeutral", "building the target into the successor"),
            ("rr_step_view_iff", "RRInitial", "assuming the starting weight to infer neutrality"),
            ("rr_step_view_iff", "rr_neutral_iff", "assuming the contact criterion in the transfer"),
            ("RRSameAction", "RRWeight", "supplying the graph in the shared action"),
            ("rr_contact", "RRInitial", "assuming the weight to select the contact"),
            ("rr_sweep", "RRRaw", "preselecting the contact to permute the views")]:
        changed = dict(data)
        root = rr.NS+theorem
        changed[root] = copy.deepcopy(data[root])
        changed[root][3].append(rr.NS+extra)
        reject(label, lambda: rr.boundary(changed, names))
    for label, new in [("preloaded weight", rr.NS+"CutWeight"),
                       ("model shortcut", rr.NS+"polar_closed"),
                       ("ambient arithmetic", "Nat")]:
        changed = dict(data)
        assert new in data
        changed[rr.DIRECT] = copy.deepcopy(data[rr.DIRECT])
        changed[rr.DIRECT][3].append(new)
        reject(label, lambda: rr.boundary(changed, names))
    for name in ["CutSum", "LocatedCut"]:
        changed = dict(data)
        changed[rr.ENTRY] = copy.deepcopy(data[rr.ENTRY])
        changed[rr.ENTRY][3].append(rr.NS + name)
        changed[rr.NS + name] = [rr.NS + name, "definition", "", []]
        reject("unneeded " + name, lambda: rr.boundary(changed, names))
    print("All reciprocal-return controls passed")


if __name__ == "__main__":
    main()
