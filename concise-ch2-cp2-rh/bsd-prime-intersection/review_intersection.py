"""Inspect the two readings and all joint statements in the verified closure."""
from check_intersection import NS, SAVED, points, ROUTES
from review_long import index, review, direct_targets, first_meetings, path


def inspect():
    review(SAVED)
    rows = index(SAVED)
    first_meetings(rows)
    direct_targets(rows)
    measures = ("BUIndependent", "BUCoeff", "BOFades", "BIcProduct", "BIcJoint", "BIcRest")
    print("Paths in definitions")
    for name in measures:
        for target in ("BUError", "BUPoint", "BUFree", "CountRead", "BODiv", "BOTotal", "BOThin"):
            route = path(rows, name, target)
            if route:
                print(route)
    tests = ("BUPoint", "BVPick", "BUSpan", "BUFree", "BUIndependent", "BCuTrace", "BPySteps",
             "BIcProduct", "BIcJoint", "BIcRest", "CountDvd", "BFsKeep", "BUCoeff", "BORepeat",
             "BOTotal", "BEBox", "BOThin", "BOFades", "BUClaim", "BUBSD")
    print("Direct statement references and full proof dependencies")
    for name in ROUTES:
        key = NS + name
        scope = points.lock.closure(rows, key)
        print(name, "type", [t for t in tests if NS + t in rows[key][4]])
        print(name, "closure", [t for t in tests if NS + t in scope])


if __name__ == "__main__":
    inspect()
