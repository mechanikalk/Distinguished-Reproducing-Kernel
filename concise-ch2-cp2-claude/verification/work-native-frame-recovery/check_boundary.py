"""Verify the geometry, observation and recovery proof paths."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
DIRECT = ['projective_plus',
 'projective_times',
 'projective_scale',
 'projective_pairing',
 'Projective.arithmetic',
 'Projective.measurements',
 'Projective.returns',
 'Projective.kernel_iff',
 'auxiliary_checks',
 'auxiliary_agreement',
 'auxiliary_pairing',
 'same_translate',
 'intrinsic_sum',
 'relabel_add',
 'cubic_interpolation',
 'RealizesKernel.extract',
 'RealizesKernel.symmetry',
 'RealizesKernel.phases']
PRIMITIVES = ['IntrinsicSum',
 'ProjectivePlus',
 'ProjectiveTimes',
 'ProjectiveScale',
 'ProjectivePairing',
 'Projective.minus',
 'Projective.opposite',
 'Projective.star',
 'Projective.inverse',
 'Projective.bit',
 'Projective.both',
 'Projective.either',
 'Projective.form',
 'Projective.denom',
 'Projective.domain',
 'Projective.metric',
 'Projective.quadrance',
 'Projective.spread',
 'Projective.FromTable']
EXCLUDE = ["LocalBook.Axis.", "LocalBook.PointCheck.", "LocalBook.Pressure.",
           "LocalBook.Profile.Uniform", "LocalBook.Profile.WeakLifts"]
BLOCKED = ["Three.irreflexive", "Three.row_laws", "Three.metric_iff_stable", "Three.rigidity",
           "solution_isomorphism", "solution_exists", "marked_unique"]
LINKS = {'Observation.cubic_decoded': ['Observation.Based.interpret',
                               'Observation.decoded',
                               'auxiliary_agreement',
                               'auxiliary_checks',
                               'RealizesKernel.read',
                               'transfer_three'],
 'Observation.measured_decoded': ['Observation.decoded',
                                  'Observation.measured_based',
                                  'RealizesMeasures.read'],
 'Observation.recognize_kernel': ['Observation.cubic_decoded', 'Observation.certified_iff'],
 'Observation.recognize_measures': ['measurement_return',
                                    'Observation.measured_decoded',
                                    'Observation.certified_iff'],
 'Projective.arithmetic': ['projective_plus',
                           'projective_times',
                           'Projective.inverse_laws',
                           'Projective.power_iff',
                           'Projective.bit_iff',
                           'Projective.both_iff',
                           'Projective.either_iff'],
 'Projective.exact_measures': ['Observation.certified_iff',
                               'Projective.returns',
                               'Projective.measurements'],
 'Projective.kernel_iff': ['Projective.power_iff',
                           'Projective.inverse_iff',
                           'Projective.form_iff',
                           'projective_pairing'],
 'Projective.measurements': ['Projective.metric_iff',
                             'Projective.domain_iff',
                             'Projective.quadrance_iff',
                             'Projective.spread_iff',
                             'Projective.star_iff',
                             'projective_pairing'],
 'Projective.rebuild': ['Observation.interpolate',
                        'Observation.table_recovery',
                        'Projective.foundations',
                        'Projective.kernel_iff',
                        'Projective.metric_iff'],
 'Projective.returns': ['measurement_return',
                        'diagonal_iff',
                        'Projective.complete_iff',
                        'Projective.metric_iff'],
 'RealizesKernel.direct_edges': ['kernel_edges', 'constant_row', 'compact_zero'],
 'RealizesKernel.extract': ['cubic_interpolation', 'Fits.unique', 'RealizesKernel.fit', 'intrinsic_sum'],
 'RealizesKernel.phases': ['RealizesKernel.symmetry',
                           'RealizesKernel.actions',
                           'two_phases',
                           'RealizesKernel.selected'],
 'RealizesKernel.symmetry': ['Bridge.samples',
                             'Bridge.intrinsic',
                             'samples_exist',
                             'RealizesKernel.extract',
                             'RealizesKernel.correspondence',
                             'RealizesKernel.direct_edges'],
 'auxiliary_agreement': ['VerticalUnit.pairing_iff', 'VerticalUnit.plus_iff', 'VerticalUnit.times_iff'],
 'auxiliary_checks': ['checks_normal', 'normal_left_auxiliary', 'auxiliary_arithmetic'],
 'calibrated_frame': ['auxiliary_checks',
                      'restore_frame',
                      'auxiliary_moves',
                      'auxiliary_reflection',
                      'axis_star'],
 'cubic_interpolation': ['Cubic.scaled', 'Cubic.complement', 'Cubic.prepare', 'Cubic.defective'],
 'frame_report': ['Projective.rebuild',
                  'Projective.exact_measures',
                  'calibrated_frame',
                  'strict_separation',
                  'RealizesKernel.phases',
                  'report'],
 'projective_pairing': ['projective_scale', 'probe_test'],
 'projective_plus': ['intrinsic_sum', 'same_translate', 'probe_rows_equal'],
 'projective_scale': ['Dilation.scale', 'Dilation.coordinates', 'scale_dilation'],
 'projective_times': ['Dilation.product', 'Dilation.second', 'scale_dilation', 'probe_multiple'],
 'return_frames': ['selected_frames',
                   'supported_frames',
                   'Observation.table_recovery',
                   'Projective.rebuild',
                   'Observation.recognize_kernel'],
 'strict_separation': ['measures_fixed', 'anti_excludes', 'axis_dichotomy'],
 'supported_frames': ['frameBook_justified',
                      'frameBook_read',
                      'runFrames',
                      'fold_back',
                      'family_closed',
                      'criterion',
                      'Preserves.read',
                      'earlier_stage',
                      'frame_report']}
AXIS_LINKS = {
    "supported_frames": ["internal", "recovered_support","accepted_output","support_congr",
                         "verification","recover_inputs","all_steps","fold_by_location"]
}
PURE = DIRECT
OPS = ["Nat.add", "Nat.mul", "Nat.sub", "Nat.pow", "Nat.le", "Nat.div",
       "Int.add", "Int.mul", "Int.sub", "Int.pow", "Int.le", "Int.ediv"]


def raw_graphs():
    row = read(W / "kernel-replay.json")["definitions"]
    names = set(row["submitted"])
    require(set(row["roots"]) == {PROFILE + n for n in PRIMITIVES}, "Graph roots")
    expected = {PROFILE + n for n in PRIMITIVES + ["Dilation", "Dilation.mk", "ProbeSum",
                "ProbeSum.mk", "ConstantRow", "Projective.pairing", "Projective.plus", "Projective.times"]}
    expected.update({"Concise.NativeIncidencePlane." + n for n in ("Origin", "Radial", "Same")})
    expected.add(BOOK + "SameRow")
    require({n for n in names if n.startswith("Concise.")} == expected, "Project primitives")
    logical = {"And", "Bool", "Decidable", "DecidableEq", "Eq", "Exists", "False",
               "Iff", "Not", "Or", "PUnit", "Unit", "instDecidableEqBool", "ite", "rfl"}
    require({n.split(".")[0] for n in names - expected} == logical, "Logical primitives")
    require(len(names) == 68 and len(row["submitted"]) == 68, "Graph closure")
    require(not any(n.startswith(("Nat", "Int", "Float")) for n in names), "Imported number")
    return sorted(names)


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 283 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 611 and d["theorem_count"] == 424, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 283, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 3105 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient") and r["type"]
                for r in types.values()), "Unsupported primitive")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 18, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 1032, "Geometry closure")
    for n in closure:
        require(not any(part in n for part in EXCLUDE), n)
    for root, required in LINKS.items():
        missing = {PROFILE + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    for root, required in AXIS_LINKS.items():
        missing = {BOOK + "Axis." + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    for root, count in [("projective_plus",580), ("projective_times",551),
                        ("projective_scale",577), ("projective_pairing",579),
                        ("Projective.arithmetic",648), ("Projective.measurements",693),
                        ("RealizesKernel.phases",798), ("supported_frames",3036), ("return_frames",3039)]:
        require(len(paths[PROFILE + root]) == count, root)
    for root in PURE:
        require(not set(OPS).intersection(paths[PROFILE + root]), root)
    for root in ("supported_frames","return_frames"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic","idempotent_iff","inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    older = sorted(n for n in closure if "LocalCheck." in n or "NativeClosureProof." in n)
    require(len(older) == 21, older)
    for root in direct:
        require(set(older) <= paths[root] and {BOOK + "Three.ground", BOOK + "Restore"} <= paths[root], root)
    raw = raw_graphs()
    require(set(raw) <= set(types), "Unreplayed definition")
    for r in ["RealizesKernel.phases","RealizesKernel.symmetry"]:
        require(PROFILE + "RealizesKernel.read" not in paths[PROFILE + r], "Full readback path")
    return dict(status="passed", raw_definitions=PRIMITIVES, raw_closure=raw,
                explicit_theorems=idx["source_theorems"], public_roots=len(names),
                owned=len(d["rows"]), axiom_dependencies=[], geometric_proofs=DIRECT,
                geometric_closure=len(closure), geometric_exclusions=EXCLUDE,
                inherited_checker_dependencies=older, blocked_global_theorems=BLOCKED,
                roots_without_builtin_operations=PURE, excluded_operations_in_those_roots=OPS,
                transitive_closure=len(types), required_paths=LINKS, required_axis_paths=AXIS_LINKS,
                sizes={n: len(paths[PROFILE+n]) for n in LINKS})


if __name__ == "__main__":
    data = inventory()
    dest = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as f:
            json.dump(data, f, indent=2)
            f.write("\n")
    require(read(dest) == data, "Boundary comparison")
    print("PASS  19 raw definitions, 18 geometric proofs, 283 public paths cover 325 explicit theorems")
