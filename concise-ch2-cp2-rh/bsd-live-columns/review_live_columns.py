"""Review same-endpoint conjunctions and the inputs of the checked proofs.

Search results are candidates. Presence in a type may be a premise or
one side of an equivalence. The proof checks are in check_live_columns.
"""
import check_live_columns as audit
from check_live_columns import NS, SAVED, points, require
import review_full_support as earlier
from review_full_support import prior, index


def scopes(rows, records, sources):
    """Compare the paths through theorem types with paths through their inputs."""
    _, routes = prior.traces(rows)
    joint = {name for name, hits in routes.items()
             if prior.RANK & hits.keys() and (prior.GROWTH | {"BOTotal"}) & hits.keys()}
    missing = joint - {NS+n for n in sources}
    require(not missing, "Unreviewed joint declarations " + str(missing))
    print("Joint declarations including aliases in the entire kernel", len(joint))
    for name in sorted(joint & records.keys()):
        inputs = []
        for binder, _, _, deps in records[name]:
            targets = set().union(*(routes[dep].keys() for dep in deps))
            if targets:
                inputs.append(binder+"("+",".join(sorted(targets))+")")
        print("Joint theorem", name.removeprefix(NS), "inputs reaching measurements", *inputs)
    return routes


def review(path):
    rows, records, sources = prior.inventory(path)
    routes = scopes(rows, records, sources)
    results = index(sources)
    print("Declarations with some n at least two", len(results), "of", len(sources))
    at = {n: entries for n, entries in results.items() if any(
        {"BOTotal","next-BOTotal","signed-total"} & {tag for tag,_ in hits}
        for _,hits in entries)}
    print("Same n with a total or signed crossing", len(at), *sorted(at))
    for n in sorted(at):
        print("Same n", n, sources[n][0], *sorted(at[n]))
    # Re-run the full earlier survey, including renamed binders, the wider
    # quantified endpoints and the direct uses of the middle-scan test.
    earlier.review(path)
    if path != SAVED:
        return
    points.lock.validate(rows, records, [audit.CORE_ENTRY, audit.ENTRY])
    require({"BDrRead","BZbJoint"} <= set(at), "Check nonunit tests")
    for name, deps in audit.DIRECT.items():
        key = NS + name
        require({audit.qualified(d) for d in deps} <= set(rows[key][3]), "Missing proof step "+name)
        print("Inputs", name, *[b[0] for b in records[key] if b[1]])
        print("Proof references", name, *sorted(k.removeprefix(NS)
              for k in set(rows[key][3])-set(rows[key][4]) if k.startswith(NS)))
    for name in ("bzf_bound","bzf_detect","bzf_cross","bzf_moment","bzf_union","bzf_seen","bzf_covered","bzf_window"):
        require(not ({"BOThin","BOFades","BUIndependent"} & routes[NS+name].keys()),
                "Review added hypothesis "+name)
    for name in ("BZfPeak","BZfColumn","BZfSeen","BZfMute","bzf_classify","BZfJoint","BZfWindow","BZfChallenge"):
        print("New measurement", *sources[name])


if __name__ == "__main__":
    prior.audit_scopes()
    for path in (audit.supplier.SAVED, SAVED):
        review(path)
