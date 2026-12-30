"""Read the original BSD totals through the same returned view.

Use --build for a guarded incremental build, --replay for a fresh build
and empty-kernel replay, or --inventory to compare the saved evidence.
"""
import gzip
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-windows"))
import check_windows as supplier
from check_windows import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-views"
SAVED = ROOT / "verification/bsd-views"
PREFIX = "BVi"
ENTRY, MODEL, RESULT = (NS + n for n in ("bvi_return", "bvi_model", "BViResult"))
LEDGER_KEY = "windows_summary_sha256"
BSD_LEDGER = "d767ce0e95eb127b171d71d984e219a4ff6e34e37d28b8d7b8bf09403d1eb227"
BRANCH = sys.modules[__name__]

RR = ROOT / "verification/reciprocal-return"
RR_LEDGER = "f128dbe11a99d8d0072430b5f5f0da84a92f322dfd59365c85fa567e2fdaabf1"
RR_SOURCES = "963ef6a2d1313fc5042495a0f490ddebf3b2d885b78e1bbabc4096bc1ad870ab"
RR_BUILD = "64ce39dd0a6ba5d1df5ba9941ae9385c3e05c0899f6ac458cc2086c457fa9a5c"

MUL, COUNT, ROW = supplier.MUL, supplier.COUNT, supplier.ROW
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
ROUTES = {
    "bvi_model": ("bvi_return", "polar_closed", "polar_recover"),
    "bvi_return": ("polar_select", "bvi_result", "bwn_result"),
    "bvi_result": ("bwn_result", "bvi_view", "bvi_action", "bvi_twice", "bvi_read"),
    "bvi_read": ("bvi_view", "bvi_action", "bvi_twice"),
    "bvi_view": ("views_table", "pencil_pin", "polar_local"),
    "bvi_action": ("views_paired", "repeat_paired", "polar_recover"),
    "bvi_twice": ("rr_sign_square", "bvi_action", "views_product", "views_through"),
}
DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bvi_return", "bvi_model")}
DIRECT["bvi_return"] = ("polar_select", "bvi_result")
STATEMENTS = {
    "bvi_return": ("BViResult",), "bvi_model": ("BViResult",), "bvi_result": ("BViResult",),
    "BViResult": ("BWnResult", "BUBSD", "BUIndependent", "BUMask", "BUCoeff", "BORepeat",
                  "BOFades", "BViRead", "SameViews", "ReadThrough", "RRReads", COUNT, ROW, MUL),
    "BViRead": ("SameViews", "ReadThrough", "RRReads", "BOTotal", "Box", "Within", COUNT, ROW),
    "bvi_view": ("SameViews", COUNT, ROW),
    "bvi_action": ("SameViews", MUL),
    "bvi_twice": ("SameViews", "ReadThrough", "RRReads", MUL),
    "bvi_read": ("BViRead", "BWnSquare"),
}
INDEPENDENT = {
    **{name: CURVE + GROWTH + ("BWnSquare", "BOTotal", "BViRead") for name in
       ("bvi_view", "bvi_action", "bvi_twice")},
    "BViRead": CURVE + GROWTH + ("BWnSquare", "BWnSlope", "BWnFlat", "BODiv"),
    "bvi_read": CURVE + GROWTH + ("BWnSlope", "BWnFlat", "BODiv"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed windows reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed windows files")
    # Use the reviewed dependency order for RRView. Existing BSD sources
    # appear only once, and all recursive local imports stay in the build.
    script = ROOT / "reciprocal-return/check_return.py"
    index = (RR / "sources.json").read_bytes()
    require(sha(script.read_bytes()) == RR_BUILD and sha(index) == RR_SOURCES,
            "Changed reciprocal return supplier")
    hashes = json.loads(index)
    ordered, external = runpy.run_path(str(script))["sources"](["RRView"])
    known = {p.stem: p for p in sources}
    approved = set(known) | set(external)
    for name, p in ordered.items():
        require(sha(p.read_bytes()) == hashes[str(p.relative_to(ROOT))], "Changed " + name)
        if name in known:
            require(p == known[name], "Different sources for " + name)
            continue
        points.lock.local_header(p.read_text(), approved)
        approved.add(name)
        sources.append(p)
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    # The measurement must use the returned rows at the two stages.
    require(MUL not in data[NS + "BViRead"][3], "Explicit product in view test")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed windows kernel")
    rows, proofs, *_ = json.loads(raw)
    pinned = {row[0]: row for row in rows}
    statements = {row[0]: row for row in proofs}
    wrappers = {supplier.ENTRY, supplier.MODEL}
    for table, previous in ((data, pinned), (records, statements)):
        require(previous.keys() - table.keys() == wrappers, "Changed inherited closure")
        for name in previous.keys() - wrappers:
            require(table[name] == previous[name], "Changed inherited declaration " + name)
    # Compare every dependency of the restricted return lemma, including
    # the declarations common to both branches.
    rr = (RR / "summary.json").read_bytes()
    require(sha(rr) == RR_LEDGER, "Changed reciprocal return reference")
    raw = gzip.decompress((RR / "kernel.json.gz").read_bytes())
    require(sha(raw) == json.loads(rr)["kernel_sha256"], "Changed reciprocal return kernel")
    rr_rows, rr_proofs, *_ = json.loads(raw)
    other = {row[0]: row for row in rr_rows}
    proof = {row[0]: row for row in rr_proofs}
    for name in points.lock.closure(other, NS + "rr_sign_square"):
        require(data.get(name) == other[name] and records.get(name) == proof.get(name),
                "Changed return dependency " + name)
    supplier.check_predecessors(pinned, statements)


if __name__ == "__main__":
    points.main(BRANCH)
