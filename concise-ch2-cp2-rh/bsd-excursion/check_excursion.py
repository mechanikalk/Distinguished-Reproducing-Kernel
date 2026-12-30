"""Audit signed excursions of original double totals.

--build [BExModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-signal"))
import check_signal as supplier
from check_signal import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-excursion"
SAVED = ROOT / "verification/bsd-excursion"
PREFIX = "BEx"
ENTRY, MODEL, RESULT = (NS + n for n in ("bex_return", "bex_model", "BExResult"))
LEDGER_KEY = "signal_summary_sha256"
BSD_LEDGER = "c31936de6e379f997fca104171524c45f0261ef200b4dd3f3e84001a04962fbb"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bex_return": ("polar_select", "bex_result", "bsg_result"),
    "bex_model": ("bex_return", "polar_closed", "polar_recover"),
    "bex_result": ("bsg_result", "bex_room", "bex_descend", "bex_force", "bsg_bridge", "bmo_reach",
                   "bsg_rank", "bo_replace", "bex_cube", "bex_joint", "bex_checks", "bex_control"),
    "bex_checks": ("bex_control", "bu_advance", "bu_interval", "bpo_first", "bo_supply"),
    "bex_control": ("bcn_sample", "bin_nested", "bex_root", "bsg_avoid", "bsg_fit", "bex_compare",
                    "bsg_meet", "bsg_outside", "bcu_points"),
    "bex_compare": ("bex_list", "bsg_fit", "bsg_compare", "bsz_cube", "bex_joint", "bv_join"),
    "bex_cube": ("bsg_cube", "bex_joint", "bsg_marks", "bv_join"),
    "bex_joint": ("bex_cell", "bsg_moving", "bsl_prime", "bex_at", "bex_gap"),
    "bex_cell": ("bsg_balance", "bu_reading", "bcu_loss", "bv_join"),
    "bex_at": ("bex_window", "bex_sign", "bex_follow", "bex_later"),
    "bex_window": ("bex_neighbor", "bcn_mass_cover", "bcn_mass_read", "bo_exists"),
    "bex_sign": ("bex_tune", "bcn_whole"),
    "bex_tune": ("bds_bound", "bds_harmonic_add"),
    "bex_later": ("bex_descend", "bo_last"),
    "bex_descend": ("bex_recur", "bex_back"),
    "bex_recur": ("bex_signed", "bb_middle_after"),
    "bex_back": ("bex_seek", "bex_follow", "brv_unit"),
    "bex_follow": ("bex_force",),
    "bex_seek": ("bex_initial", "bex_harmonic", "bex_search", "bcn_mass_read", "bmo_loss_cancel"),
    "bex_search": ("bex_charge", "bk_next"),
    "bex_charge": ("bex_pair_bound",),
    "bex_initial": ("bds_finite",),
    "bex_harmonic": ("bds_harmonic", "bds_harmonic_block", "bcn_mass_cover"),
    "bex_force": ("bex_cut", "brv_cut", "brv_tail", "brv_pair", "bex_excess", "bex_restore", "bex_find"),
    "bex_cut": ("brv_prefix", "bcn_mass_read", "bex_mass_low", "bex_head"),
    "bex_mass_low": ("bex_mass", "bex_mass_scale"),
    "bex_head": ("bex_early", "bex_cost", "bsp_abel", "bsp_early", "ba_lower", "ba_unit_at",
                 "bcn_mass_cover", "brv_mean_cover"),
    "bex_early": ("bsp_prefix_bound",),
    "bex_find": ("bex_limit", "bmo_zero", "bmo_mono"),
    "bex_limit": ("bex_scan", "bk_transfer", "bmo_budget"),
    "bex_scan": ("brv_silent", "bmo_at", "bmo_step"),
    "bex_room": ("bmo_pow",),
    "bex_gap": ("bex_power", "bex_slices", "bsl_data"),
    "bex_power": ("bmo_mono", "bmo_pow", "bmo_live", "bds_bound", "bpo_diff", "bo_signed"),
    "bex_slices": ("bsl_active", "bsg_lower", "bex_small", "bex_blank", "bex_find", "bex_rise"),
    "bex_small": ("ba_small", "bex_div_unit", "bmo_loss_totals", "bds_reverse"),
    "bex_blank": ("bsg_late_total", "bsz_first"),
    "bex_unit": ("bex_unit_scan",),
    "bex_div_unit": ("bex_unit_scan",),
    "bex_rise": ("bex_unit", "bsz_totals"),
}
STATEMENTS = {
    "bex_return": ("BExResult",), "bex_model": ("BExResult",),
    "BExResult": ("BSgResult", "BUBSD", "BSgClaim", "BExRoom", "BExHit", "BExCube", "BExJoint",
                  "BExChecks", "BExControl", "BUChain", "BUFree",
                  "BUIndependent", "BSgRealize", "BOThin", "BOFades", "BUCoeff", "BUMask", "BORepeat",
                  "BOScan", "BCnPart", "BOTotal", "BODiv", "BExRecur", "BCuList", "BVOutside", POWER, SUM, MUL),
    "BExChecks": ("BORepeat", "BUCoeff", "BCnSample", "BVList", "BSgFit", "BCuList", "BPoAt",
                  "BCuFresh", "BInStack", "BVOutside", "BSgAt", "BSgCompare", "BSzGrid", "BExJoint", POWER),
    "BExControl": ("BCnSample", "BInNested", "BVList", "BCuList", "BSgMeet", "BSgFresh", "BSgFit",
                   "BPoAt", "BUSpan", "BSgInside", "BSgCompare", "BExJoint", "BSzGrid", POWER),
    "bex_control": ("BUChain", "BULive", "BUFree", "BInReach", "BExControl", "BORepeat", "BUCoeff"),
    "bex_checks": ("BUIndependent", "BExChecks", "BUMask", "BInReach"),
    "bex_root": ("BInNested", "Concise.NativeIncidenceDiagram.LocalBook.SameRow"),
    "BExCube": ("BVPick", "BCuCorners", "BCuList", "BSgInside", "BSgCompare", "BSzGrid", "BExJoint",
                "BVOutside", "BUFree", "BInStack", "BUCoeff", "BORepeat", POWER),
    "BExJoint": ("BExCell", "BExAt", "BExGap", "BExRoom", "BACovers", "CountDvd", "BUCoeff",
                 "BOFades", "BSlSlice", "Whole", SUM),
    "BExCell": ("BVTally", "BUCount", "BSlFirst", "Concise.NativeIncidenceDiagram.LocalBook.SameRow", "Smaller", SUM, MUL),
    "BExAt": ("BCnPart", "BCnCovers", "BOScan", "Box", "BOFades", "BExHit", "Whole", MUL, POWER),
    "BExHit": ("BOTotal", "Smaller", COUNT, POWER, MUL),
    "BExRoom": ("Within", COUNT, POWER, MUL, SUM),
    "BExRise": ("BOTotal", "Smaller", COUNT, POWER, SUM, MUL),
    "BExGap": ("BOTotal", "Smaller", COUNT, POWER, SUM, MUL),
    "bex_force": ("BExHit", "BCnPart", "BOScan", "BODiv", "BOTotal", "Within", POWER, MUL),
    "BExAbove": ("BOTotal", "Within", "Smaller", SUM, MUL),
    "BExRecur": ("Whole", "BExAbove", COUNT),
    "bex_follow": ("BExHit", "BExRecur", "BCnPart", "BODiv", "BOScan", POWER),
    "bex_descend": ("BExRecur", "BOFades", "BOData"),
    "bex_later": ("BExRecur", "BOFades", "BODiv"),
    "bex_back": ("BExRecur", "BODiv", "BOData"),
    "bex_seek": ("BExAbove", "BCnPart", "BOScan", "Whole", SUM, MUL),
    "bex_search": ("BExAbove", "BCnPart", "BOScan", SUM, MUL),
    "bex_head": ("BSpSlice", "BOScan", "BOTotal", "BODiv", "Smaller", "BCnCovers", "BACovers"),
    "bex_cut": ("BRvCut", "BCnPart", "BOTotal", "BODiv", "Smaller"),
    "bex_sign": ("BCnPart", "Box", "Whole", "Within", SUM, MUL),
    "bex_window": ("BOScan", "BCnPart", "BCnCovers", "Within", SUM),
    "bex_limit": ("BMoHigh", "BOTotal", "BODiv", POWER, MUL),
    "bex_cell": ("BORepeat", "BUCoeff", "BCuList", "BVOutside", "BSlFirst", "BExCell"),
    "bex_gap": ("BOFades", "BExRoom", "BExGap", "BSlSlice", "BUCoeff", "BACovers"),
    "bex_power": ("BExRise", "BExGap", POWER, MUL),
    "bex_slices": ("BOFades", "BExRise", "BSlSlice", "BUCoeff", "BACovers"),
}
RANK = supplier.RANK
TEST = supplier.TEST
CURVE = supplier.CURVE
CLAIMS = supplier.CLAIMS
GROWTH = supplier.GROWTH
INDEPENDENT = {
    "BExChecks": RANK + ("BUFree", "BSgRealize", "BSgBuild", "BSgMeet", "BSgFresh", "BInNested"),
    "bex_compare": RANK + ("BUFree", "BSgRealize", "BSgBuild", "BSgMeet", "BSgFresh", "BInNested"),
    **{n: CURVE + GROWTH + ("BUFree", "BSgRealize", "BSgFit", "BORepeat") for n in
       ("BExHit", "BExGap", "BExRoom", "BExRise", "bex_room", "bex_power", "bex_cut",
        "bex_find", "bex_window", "bex_sign", "bex_force", "bex_head", "bex_scan", "bex_limit",
        "BExAbove", "BExRecur", "bex_seek", "bex_search", "bex_follow", "bex_back", "bex_harmonic")},
    **{n: CURVE + ("BUFree", "BSgFit", "BSgRealize") for n in
       ("BExAt", "bex_at", "bex_recur", "bex_descend", "bex_later")},
    **{n: RANK + ("BUFree", "BSgFit", "BSgRealize") for n in
       ("BExJoint", "bex_joint", "bex_slices", "bex_gap")},
    **{n: RANK + GROWTH + ("BUFree", "BSgFit", "BSgRealize") for n in ("BExCell", "bex_cell")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed signal reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed signal files")
    return sources


DIRECT = {
    "bex_return": ("polar_select", "bex_result"),
    **{name: ROUTES[name] for name in
       ("bex_result", "bex_checks", "bex_control", "bex_compare", "bex_cube", "bex_joint", "bex_cell", "bex_at", "bex_window", "bex_sign",
        "bex_back", "bex_later", "bex_follow", "bex_descend", "bex_recur", "bex_seek",
        "bex_charge", "bex_search", "bex_force", "bex_cut", "bex_head", "bex_find", "bex_limit", "bex_scan",
        "bex_gap", "bex_power", "bex_slices", "bex_small", "bex_blank", "bex_rise")},
}


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bex_result without the bex_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed signal kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bsg_result directly. Compare every inherited
    # declaration and proof except the previous return and model wrappers,
    # which only occur in the pinned supplier's own kernel.
    pinned = {row[0]: row for row in rows}
    statements = {row[0]: row for row in proofs}
    wrappers = {supplier.ENTRY, supplier.MODEL}
    for table, previous in ((data, pinned), (records, statements)):
        require(previous.keys() - table.keys() == wrappers, "Changed inherited closure")
        for name in previous.keys() - wrappers:
            require(table[name] == previous[name], "Changed inherited declaration " + name)
    # Run the predecessor's direct-use checks on its actual entry, never
    # inserting pinned declarations into the fresh kernel's proof graph.
    supplier.check_predecessors(pinned, statements)
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
