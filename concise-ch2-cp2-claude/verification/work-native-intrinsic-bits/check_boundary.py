"""Verify intrinsic arithmetic and point logic without Bool or Nat."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
STATE = "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."


def state_names(short):
    return [STATE + n for n in short.split()]


INDEXED = state_names("OrbitSource StripBit StripBoth StripEither StripComplement StripSum StripDifference StripProduct StripInverse StripPower AtUnit AtBit TableConjunction TableDisjunction TableNegation TableImplication ReadsBit VerifiedBit")
DIRECT = """
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.strip_algebra
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.chart_measurements
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.chart_operations
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.chart_inverse_pairing
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.chart_inverse_product
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.chart_inverse_value
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripTruth.at_zero
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripTruth.at_one
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripTruth.binary
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripTruth.negation
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unit_shift_zero
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.incident_anchor
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.unsigned
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.point_logic
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.intrinsic_chart
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.intrinsic_recovery
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.readback
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.verified
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.coverage_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bit_self
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.table_laws
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.modus_ponens
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.proof_step
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.represented_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.diagonal_label
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.unit_only
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.chart_marks
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.bit_only
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.read_bit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.readable
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.unique_bit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.read_binary
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.read_negation
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit.convert
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.read_implication
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.strip_truth
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.bits
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripTruth.one
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripTruth.zero
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripTruth.readable
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripTruth.unique
""".split()
LINKS = {
    STATE + 'strip_algebra': [STATE + 'BitAlgebra', STATE + 'ShearArithmetic', STATE + 'StripBit', STATE + 'StripBitValue', STATE + 'StripBoth', STATE + 'StripComplement', STATE + 'StripEither', STATE + 'StripTruth', 'OrbitPlane.Spine'],
    STATE + 'OrbitSource.chart_measurements': [STATE + 'DirectMeasurements', STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.unsigned', STATE + 'ray_change', STATE + 'ray_domain', STATE + 'ray_flip', STATE + 'ray_perpendicular', STATE + 'ray_single', STATE + 'ray_zero_iff', STATE + 'side_reverse', STATE + 'side_unique', STATE + 'side_zero', STATE + 'vertex_domain', STATE + 'vertex_pythagoras', STATE + 'vertex_single', STATE + 'vertex_spread_law'],
    STATE + 'OrbitSource.chart_operations': [STATE + 'DirectOperations', STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.unsigned', STATE + 'perpendicular_sum', STATE + 'scaled_product', STATE + 'shear_arithmetic', STATE + 'side_add', STATE + 'side_mul', STATE + 'side_present'],
    STATE + 'OrbitSource.chart_inverse_pairing': [STATE + 'LinkedPair', STATE + 'OrbitSource', STATE + 'SymmetryPairing'],
    STATE + 'OrbitSource.chart_inverse_product': [STATE + 'OrbitSource', STATE + 'OrbitSource.chart_inverse_pairing', STATE + 'SymmetryInverse', STATE + 'SymmetryProduct', STATE + 'axis_pairing'],
    STATE + 'OrbitSource.chart_inverse_value': [STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.chart_inverse_product', STATE + 'SymmetryInverse', STATE + 'axis_product'],
    STATE + 'StripTruth.at_zero': [STATE + 'BitValue', STATE + 'StripTruth', STATE + 'StripTruth.unique', STATE + 'StripTruth.zero'],
    STATE + 'StripTruth.at_one': [STATE + 'BitValue', STATE + 'StripTruth', STATE + 'StripTruth.one', STATE + 'StripTruth.unique'],
    STATE + 'StripTruth.binary': [STATE + 'BitValue', STATE + 'StripBoth', STATE + 'StripEither', STATE + 'StripTruth', STATE + 'StripTruth.at_one', STATE + 'StripTruth.at_zero', STATE + 'StripTruth.one', STATE + 'StripTruth.zero'],
    STATE + 'StripTruth.negation': [STATE + 'BitValue', STATE + 'ShearArithmetic', STATE + 'StripComplement', STATE + 'StripTruth', STATE + 'StripTruth.at_one', STATE + 'StripTruth.at_zero', STATE + 'StripTruth.one', STATE + 'StripTruth.zero', 'OrbitPlane.Spine'],
    STATE + 'unit_shift_zero': [STATE + 'ShiftEntry', STATE + 'shifted_increment', STATE + 'slide_relation', 'OrbitPlane.Spine'],
    STATE + 'incident_anchor': ['Generation.Anchor', STATE + 'Expansion', STATE + 'unit_shift_zero'],
    STATE + 'OrbitSource.unsigned': ['Bridge.edge', 'Generation.Anchor', STATE + 'Expansion', STATE + 'LabelUse', STATE + 'Links', STATE + 'OrbitSource', STATE + 'Transport.links', STATE + 'Variation', STATE + 'expand_at', STATE + 'incident_anchor', STATE + 'path_evolve', STATE + 'unit_shift_zero', STATE + 'variation_self'],
    STATE + 'OrbitSource.point_logic': [STATE + 'OrbitSource', STATE + 'OrbitSource.coverage_iff', STATE + 'OrbitSource.modus_ponens', STATE + 'OrbitSource.read_binary', STATE + 'OrbitSource.read_implication', STATE + 'OrbitSource.read_negation', STATE + 'OrbitSource.readable', STATE + 'OrbitSource.represented_iff', STATE + 'OrbitSource.verified', STATE + 'PointLogic', STATE + 'StripTruth.readable'],
    STATE + 'OrbitSource.intrinsic_chart': [STATE + 'IntrinsicChart', STATE + 'OrbitSource', STATE + 'OrbitSource.bit_only', STATE + 'OrbitSource.bits', STATE + 'OrbitSource.chart_inverse_product', STATE + 'OrbitSource.chart_measurements', STATE + 'OrbitSource.chart_operations', STATE + 'OrbitSource.point_logic', STATE + 'OrbitSource.unit_only', STATE + 'axis_product', STATE + 'strip_algebra'],
    STATE + 'intrinsic_recovery': ['Direction.Thin', STATE + 'IntrinsicChart', STATE + 'Links', STATE + 'OrbitSeparated', STATE + 'OrbitSource.chart_inverse_product', STATE + 'OrbitSource.chart_measurements', STATE + 'OrbitSource.chart_operations', STATE + 'OrbitSource.coverage_iff', STATE + 'OrbitSource.intrinsic_chart', STATE + 'OrbitSource.point_logic', STATE + 'OrbitSource.table_laws', STATE + 'OrbitSource.unsigned', STATE + 'PathEquation', STATE + 'ProbeFrame', STATE + 'strip_algebra', STATE + 'strip_truth'],
    STATE + 'OrbitSource.readback': [STATE + 'AtBit', STATE + 'AtUnit', STATE + 'IntrinsicChart', STATE + 'OrbitSource', STATE + 'OrbitSource.chart_measurements', STATE + 'OrbitSource.chart_operations', STATE + 'OrbitSource.intrinsic_chart', STATE + 'OrbitSource.modus_ponens', STATE + 'OrbitSource.point_logic', STATE + 'OrbitSource.table_laws', STATE + 'OrbitSource.unsigned', STATE + 'OrbitSource.verified', STATE + 'TableImplication', STATE + 'VerifiedBit', STATE + 'strip_algebra', STATE + 'strip_truth'],
    STATE + 'OrbitSource.verified': [STATE + 'OrbitSource', STATE + 'OrbitSource.read_bit', STATE + 'OrbitSource.unit_only', STATE + 'StripTruth.one', STATE + 'VerifiedBit', STATE + 'diagonal_label'],
    STATE + 'OrbitSource.coverage_iff': [STATE + 'BitCoverage', STATE + 'OrbitSource', STATE + 'OrbitSource.readable', STATE + 'OrbitSource.unit_only', STATE + 'StripTruth.readable'],
    STATE + 'bit_self': [STATE + 'AtBit', STATE + 'AtUnit', STATE + 'ReadsBit'],
    STATE + 'OrbitSource.table_laws': [STATE + 'AtBit', STATE + 'AtUnit', STATE + 'OrbitSource', STATE + 'OrbitSource.read_binary', STATE + 'OrbitSource.read_implication', STATE + 'OrbitSource.read_negation', STATE + 'ReadsBit', STATE + 'TableConjunction', STATE + 'TableDisjunction', STATE + 'TableImplication', STATE + 'TableNegation', STATE + 'bit_self'],
    STATE + 'OrbitSource.modus_ponens': [STATE + 'AtBit', STATE + 'AtUnit', STATE + 'OrbitSource', STATE + 'OrbitSource.read_binary', STATE + 'OrbitSource.read_implication', STATE + 'OrbitSource.read_negation', STATE + 'OrbitSource.table_laws', STATE + 'TableImplication'],
    STATE + 'OrbitSource.proof_step': [STATE + 'AtUnit', STATE + 'OrbitSource', STATE + 'OrbitSource.read_implication', STATE + 'ReadsBit', STATE + 'TableImplication'],
    STATE + 'OrbitSource.represented_iff': [STATE + 'OrbitSource', STATE + 'OrbitSource.unique_bit', STATE + 'ReadsBit', STATE + 'ReadsBit.convert'],
    STATE + 'diagonal_label': [STATE + 'CoLabel', STATE + 'Expansion', STATE + 'PanelMove', STATE + 'ShiftEntry', STATE + 'entry_unique', STATE + 'panel_left', STATE + 'panel_trans', 'OrbitPlane.Spine'],
    STATE + 'OrbitSource.unit_only': ['Bridge.edge', 'Generation.Frame.axis', STATE + 'AtUnit', STATE + 'Expansion', STATE + 'Links', STATE + 'OrbitSource', STATE + 'PencilSketch.axis', STATE + 'ProbeFrame.axis', STATE + 'Transport.links', STATE + 'Variation', STATE + 'diagonal_label', STATE + 'expand_at', STATE + 'path_evolve', STATE + 'variation_self', 'OrbitPlane.Spine.axis', 'Seed.Incidence.axis'],
    STATE + 'OrbitSource.chart_marks': [STATE + 'OrbitSource', STATE + 'OrbitSource.unit_only'],
    STATE + 'OrbitSource.bit_only': [STATE + 'AtBit', STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.unit_only', STATE + 'StripBit'],
    STATE + 'OrbitSource.read_bit': [STATE + 'BitValue', STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.bit_only', STATE + 'OrbitSource.unit_only', STATE + 'ReadsBit'],
    STATE + 'OrbitSource.readable': [STATE + 'OrbitSource', STATE + 'OrbitSource.read_bit', STATE + 'ReadsBit', STATE + 'StripTruth.readable'],
    STATE + 'OrbitSource.unique_bit': [STATE + 'OrbitSource', STATE + 'OrbitSource.read_bit', STATE + 'ReadsBit', STATE + 'StripTruth.unique'],
    STATE + 'OrbitSource.read_binary': [STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.read_bit', STATE + 'ReadsBit', STATE + 'StripBoth', STATE + 'StripEither', STATE + 'StripTruth.binary', STATE + 'TableConjunction', STATE + 'TableDisjunction'],
    STATE + 'OrbitSource.read_negation': [STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.read_bit', STATE + 'ReadsBit', STATE + 'StripComplement', STATE + 'StripTruth.negation', STATE + 'TableNegation'],
    STATE + 'ReadsBit.convert': [STATE + 'ReadsBit'],
    STATE + 'OrbitSource.read_implication': [STATE + 'OrbitSource', STATE + 'OrbitSource.read_binary', STATE + 'OrbitSource.read_negation', STATE + 'OrbitSource.readable', STATE + 'ReadsBit', STATE + 'ReadsBit.convert', STATE + 'StripTruth.readable', STATE + 'TableImplication'],
    STATE + 'strip_truth': [STATE + 'ShearArithmetic', STATE + 'StripBoth', STATE + 'StripEither', STATE + 'StripTruth', 'OrbitPlane.Spine'],
    STATE + 'OrbitSource.bits': [STATE + 'Links', STATE + 'OrbitSource', STATE + 'StripTruth', STATE + 'strip_truth'],
    STATE + 'StripTruth.one': [STATE + 'BitValue', STATE + 'StripTruth'],
    STATE + 'StripTruth.zero': [STATE + 'BitValue', STATE + 'StripTruth'],
    STATE + 'StripTruth.readable': [STATE + 'BitValue', STATE + 'StripTruth', STATE + 'StripTruth.one', STATE + 'StripTruth.zero'],
    STATE + 'StripTruth.unique': [STATE + 'BitValue', STATE + 'StripTruth', STATE + 'StripTruth.one', STATE + 'StripTruth.zero'],
}

BLOCKED = ["Three.irreflexive", "Three.row_laws", "Three.metric_iff_stable", "Three.rigidity",
           "solution_isomorphism", "solution_exists", "marked_unique"]
EXCLUDE = ["LocalBook.Axis.", "LocalBook.PointCheck.", "LocalBook.Pressure",
           "LocalBook.Profile.Uniform", "LocalBook.Profile.WeakLifts", "LocalBook.Three",
           "LocalBook.Restore", "LocalCheck.", "NativeClosureProof.", "GaussianCode",
           "PointTests", "ArithmeticLaws", "Projective.power", "Profile.Seed.Limits"]


def family(label, roots, count, digest):
    row = read(W / "kernel-replay.json")[label]
    names = set(row["submitted"])
    require(set(row["roots"]) == {PROFILE + n for n in roots}, label)
    require(len(names) == len(row["submitted"]) == count, label)
    data = ("\n".join(sorted(names)) + "\n").encode()
    require(hashlib.sha256(data).hexdigest() == digest, "Changed raw dependencies")
    for n in names:
        require(not any(part in n for part in EXCLUDE), n)
        require(not n.startswith(("Nat", "Int", "List", "Float", "Rat")), n)
    return sorted(names)


def raw_families():
    initial = family("initial", INDEXED, 92, "d28b793b25f98668aef367baabe25faec0712c19bee893719ebc907d27617be3")
    expected = set("""And
    And.intro
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ConstantRow
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Thin
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum
    Concise.NativeIncidenceDiagram.LocalBook.Profile.KernelEdges
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Address
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongColumn
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongPencil
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongPencil.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AtBit
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AtUnit
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AxisCover
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ChainAt
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CoLabel
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Contrast
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Coupled
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.JointColumn
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.JointEntry
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.JointPanel
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.JointPath
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.JointStable
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.JointTrack
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LabelUse
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LinkedPair
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSeparated
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Partner
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PathEquation
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PointShift
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RawOrient
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RawPath
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RawSwap
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadsBit
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RespectsPencils
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RespectsPencils.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Role
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SaturatedRead
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ShearPath
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ShearTest
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ShearTest.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Strip
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripBit
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripBoth
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripComplement
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripDifference
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripEither
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripInverse
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripPower
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripProduct
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StripSum
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SymmetryPairing
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TableConjunction
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TableDisjunction
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TableImplication
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TableNegation
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Variation
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Varies
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VerifiedBit
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
    Concise.NativeIncidenceDiagram.LocalBook.SameRow
    Concise.NativeIncidencePlane.Corner
    Concise.NativeIncidencePlane.Grid
    Concise.NativeIncidencePlane.Origin
    Concise.NativeIncidencePlane.Radial
    Concise.NativeIncidencePlane.Same
    Eq
    Eq.refl
    Exists
    Exists.intro
    False
    Iff
    Iff.intro
    Ne
    Not
    Or
    Or.inl
    Or.inr""".split())
    require(set(initial) == expected, "Raw relational vocabulary")
    return dict(initial=initial)


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 41 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 62 and d["theorem_count"] == 41, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 41, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 1257 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(d["intrinsic_proofs"] == [PROFILE + STATE + "intrinsic_recovery"], "Intrinsic recovery replay")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 1257, "Geometry closure")
    for n in closure:
        require(not any(part in n for part in EXCLUDE), n)
        require(not n.startswith(("Nat", "Int", "List", "Float", "Rat")), n)
    require({PROFILE + n for n in LINKS} == names, "Link coverage")
    for root, required in LINKS.items():
        missing = {PROFILE + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    families = raw_families()
    for name, members in families.items():
        require(set(members) <= set(types), name)
    geometric = ['Continuity.Cover', 'Continuity.Filled', 'Continuity.Separated', 'Continuity.Settled', 'Basis.SelectedLimits', 'Basis.Coverage', 'Basis.Basic', 'Flow.GraphClosed', 'Flow.TableLimits', 'Flow.Sample', 'Seed.ReachedStep', 'Flow.Continuity', 'Seed.InitialRows', 'Seed.Limits', 'Flow.Ready', 'Flow.ClosedTable', 'OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OneSource']
    touched = {name for name in DIRECT if any(PROFILE + p in paths[PROFILE + name] for p in geometric)}
    require(touched == set("""""".split()), "Coverage and separation frontier")
    route_exclusions = {name: geometric for name in DIRECT if name not in touched}
    require(len(route_exclusions) == 41, "Geometry without coverage or separation")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    raw_exclusions = """Trial JointStop Scan Finished HalfTurn Turn Datum ReturnsAt WholeComparison
        Nat Int List Bool DualTests OrbitMeasure NormTest SquareValue NormBelow Spine Anchor Adjoint
        UnitCoverage NormComparison Source OneSource DrawAdd DrawMultiply DrawRead Plus Times
        TableMetric metric OrbitEquation Cube Dual TableReturnTo OrbitTable ShearArithmetic""".split()
    forbidden_by_step = {"initial": raw_exclusions}
    require(not any(n.split(".")[-1] in raw_exclusions for n in families["initial"]), "Raw relational tests")
    definitions = {v["root"]: set(v["all_dependencies"]) for v in d["measurement_definitions"]}
    require(set(definitions) == {PROFILE + n for n in INDEXED} and
            len(definitions) == len(d["measurement_definitions"]), "Definition coverage")
    require(set().union(*definitions.values()) == set(families["initial"]), "Definition replay")
    for root, deps in definitions.items():
        require(root in deps, root)
    for root, deps in {"OrbitSource": "ProbeFrame OrbitSeparated PathEquation",
                       "TableConjunction": "OrbitSource StripBoth",
                       "TableDisjunction": "OrbitSource StripEither",
                       "TableNegation": "OrbitSource StripComplement",
                       "TableImplication": "TableNegation TableDisjunction",
                       "StripComplement": "StripBit StripDifference",
                       "StripBit": "StripProduct", "StripBoth": "StripProduct StripBit",
                       "StripEither": "StripSum StripProduct StripDifference StripBit",
                       "ReadsBit": "AtUnit AtBit", "VerifiedBit": "ReadsBit AtUnit"}.items():
        require({PROFILE + STATE + n for n in deps.split()} <= definitions[PROFILE + STATE + root], root)
    excluded = """Nat Int List Bool Cube Dual DualTests Three Datum ReturnsAt Surveyed
        Scan TableReturnTo Finished JointStop HasReturn OrbitEquation WholeComparison OrbitTable
        RecoveredGeometry RayArithmetic RayGeometry DirectReport WithDirect""".split()
    forbidden_by_step["all"] = excluded
    for name, deps in paths.items():
        require(not {n.split(".")[-1] for n in deps}.intersection(excluded), name)
        require(not any(n.startswith(("Bool.", "Classical.", "Quot.", "Nat.", "Int.", "List."))
                        or n.endswith(".Projective.form") for n in deps), name)
    for name, count in {"intrinsic_recovery": 1253, "OrbitSource.unsigned": 943,
                        "OrbitSource.chart_inverse_value": 949, "OrbitSource.point_logic": 1171,
                        "OrbitSource.readback": 1253, "OrbitSource.coverage_iff": 1143}.items():
        require(len(paths[PROFILE + STATE + name]) == count, name)
    auxiliaries = {"OrbitSource." + n for n in ("readback", "chart_inverse_value", "chart_marks", "proof_step")}
    require(closure - paths[PROFILE + STATE + "intrinsic_recovery"] ==
            {PROFILE + STATE + n for n in auxiliaries}, "Intrinsic chart coverage")
    from checkpoint import check_kernel
    runs = read(W / "kernel-replay.json")
    counts = {k: dict(roots=len(v["roots"]), submitted=len(v["submitted"]),
                      extra_recursors=len(v["generated_recursors"])) for k, v in runs.items()}
    check_kernel(d, dict(public_theorems=len(names), empty_kernel_replay=counts), dict(families=families))
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 41 and set(independent) == direct and len(pure) == 41, "Arithmetic boundary")
    return dict(status="passed", definition_dependencies={k: sorted(v) for k,v in definitions.items()}, families=families, route_exclusions=route_exclusions,
                explicit_theorems=idx["source_theorems"], public_roots=len(names),
                owned=len(d["rows"]), axiom_dependencies=[], geometric_proofs=DIRECT,
                geometric_closure=len(closure), geometric_exclusions=EXCLUDE,
                blocked_global_theorems=BLOCKED, roots_without_Nat=independent,
                roots_without_Bool_Nat_Int_List=pure, transitive_closure=len(types),
                early_exclusions=forbidden_by_step, required_paths=LINKS, 
                sizes={n: len(paths[PROFILE+n]) for n in LINKS})


if __name__ == "__main__":
    data = inventory()
    dest = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as out:
            json.dump(data, out, ensure_ascii=False, indent=2)
            out.write("\n")
    require(read(dest) == data, "Dependency inventory out of date")
    print("PASS  18 definitions, 41 proofs free of Bool and Nat, all 41 public theorems replayed")

