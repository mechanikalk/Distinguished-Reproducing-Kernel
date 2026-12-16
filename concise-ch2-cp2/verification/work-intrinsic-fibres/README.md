# Compact dual selection from the table and its paired runs

[select_function](FibreSelection.lean#L42) starts with a type X, a function
F of two points, and three marks e, f, o. Write K(x,y,z) for F(x,y) = z
and P for the binary incidence Links K. The proof constructs a closed
comparison table on paired points. It does not enumerate candidate
geometries, require a classification theorem, supply a scalar field, or
specify a dimension.

Given flags u and v, write π for the point projection. The constructed
operation has the following two components.

    G(u,v) = (F(πu,πv), F(πv,πu))

[The reverse cell](FibreRead.lean) gives the partner of the forward cell.
Both projections come from F. Every original point has a flag above it.
For every u, v, w the new comparison G(u,v) = w holds exactly when
F(πu,πv) = πw. This includes the output label. Whole comparison holds for
both tables. The construction recovers the full marked basis on flags.

## Simultaneous requirements

The three tests for a function apply at **one common frame**.

* [OrbitSource](../work-native-orbit-return/NativeOrbitReturnRebuild.lean#L18)
  asks for a probe frame, orbit separation, thin incidence rows and a
  solution of the path equation.
* [HasReturn](../work-native-role-return/NativeRoleDiagonal.lean#L34)
  asks for an output at the unit diagonal with a back-projection returning
  it to the designated row.
* [Meets](FibreRun.lean#L41) tests the incidence of runs on the marked ray.
  Each admissible run meets at least one point. At least one endpoint of
  every incident axial pair is met by some run. A stationary run at e
  can meet only e.

A [paired run](FibreRun.lean#L38) uses a generator recognized by the
incidence, expressions evaluated along the marks, a speed bound and a
machine actually emitting paired samples. The pairing need only be
provided along that run. The speed bound asks that the squared difference
of any two samples at or after j, multiplied by j+1, can be completed to
the unit by adding a positive rational amount. The [meeting test](../work-native-projective-continuity/NativeContinuityIntersection.lean#L29)
requires a two-step connection from the sample at **each** mark j to the
candidate point. Each step uses the incidence ball with squared radius
parameter 1/(j+1). Addition, inverse, conjugation and square norm in
these tests are relations defined by incidence. No quadrance graph is
supplied.

For an arbitrary ternary relation, [FrameTest](FibreFrame.lean#L39)
also requires uniqueness at the unit diagonal. A function gives this
immediately. The [input trace](probes/Inputs.json) has 127 distinct
declarations, compared with 144 in the [earlier criterion](../work-intrinsic-contacts/probes/Inputs.json).
These counts include constructors and logical primitives. They are not
counts of independent premises.

## How the tests interact

1. [Lifting each run and descending it](FibreRun.lean#L48) identifies
   actual paired output with ordinary output on flags and transports the
   entire meeting condition. [Uniqueness at the unit](FibreUnit.lean)
   gives separation there. [Together](FibreEquivalent.lean#L35), coverage
   and the existence of meetings give a settled answer for every run.
   [Every run has a unique meeting point](FibreEquivalent.lean#L71) and
   reproduces that point's incidence column exactly.
2. [frame_iff](FibreFrame.lean#L51) characterizes the relational test by
   the recovered geometric tests and a marked realization of the actual
   pullback table. [paired_realization](FibreFrame.lean#L84) gives whole
   comparison already at this stage. The separate [reading equivalence](FibreEquivalent.lean#L65)
   connects meetings to the earlier pair of rotated observations.
3. [Three columns](FibreClosure.lean#L37) promote limits of actual runs to
   full closure. The [negative probes](FibreProbe.lean) are their own
   partners. For each probe, one evaluator on the original column supplies
   both components of the flag output. The [earlier interval proof](../work-intrinsic-probes/README.md)
   uses −1/6, −1/4 and −5/18. Their cubic actions give overlapping
   intervals that approximate rapid real codes. For F, each evaluator is
   simply x ↦ F(x,y). For a relation, having an evaluator for a column
   is stronger data than having an output existentially in each cell.
4. [recover_streams](FibreSelection.lean#L68) derives the former scalar
   recurrence and column conditions from Meets under the marked return
   of a function table. It proves the converse too. This changes the
   form of the test and what must be supplied about streams. It does
   not claim a strict weakening for function tables.

## What returns and what remains open

[repeat_at](FibreRepeat.lean#L76) proves that the new function table
satisfies the frame test again at the lifted e, f and o. The recovered
orientation can be retained as well. In particular the new incidence
admits a representative of the partner motion. [return_section](FibreReturn.lean#L38)
then gives a stronger result on a second pass. Write H for the second
paired operation. There is a map σ from the first flag plane to the
second with

    π₂(σ x) = x
    H(σ x, σ y) = σ(G(x,y))
    σ(π₂(H(u,v))) = H(u,v)

Thus projection after σ is the identity everywhere on the first plane.
The reverse composition fixes all outputs. Its equality to the identity
at every point of the second plane is open. This is a split projection
preserving the operation. It establishes neither literal equality of the
two carriers nor a unique fixed point of the original datum.

[unique_function](FibreReturn.lean#L69) relates any two passing function
tables by a correspondence total in both directions. It preserves and
reflects comparisons and has unique matches at actual outputs.
[original_function](FibreSelection.lean#L76) gives the criterion for the
original carrier, including a nontrivial motion fixing the two frame
marks. [function_existence](FibreReturn.lean#L58) gives an equivalence
between existence of a passing function table and existence of a closed
function table with whole comparison. Neither side is constructed here.

The [explicit example](FibreBoundary.lean#L20) has both signed partners,
whole comparison, central roots, marked return and a periodic motion.
The conjunction Meets fails at its displayed frame. No orientation
gives even the intermediate Three structure on those flags. This
result does not isolate which individual clause fails. [frame_wlpo](FibreFrame.lean#L98)
shows that any realization of the frame test would decide, for each
Boolean sequence, whether all its entries are false or it is impossible
that all entries are false. This logical consequence already holds for
a ternary relation with no evaluator assumption.

The construction selects the project's internal compact comparison.
Identifying it with the classical analytic CH²/CP² spaces and deriving
the input tests from a weaker relational datum remain open. In particular
the covered points and the meeting rule are substantive hypotheses.

## What was checked

The [replay program](FibreReplay.lean) starts with an empty kernel
environment at trust level zero for each row below. It rejects axioms,
quotient primitives, unsafe declarations, partial definitions and every
declaration owned by any of the [37 historical family modules](forbidden.txt).
The inherited source import path still includes those modules. Neither
Mathlib nor Drk appears in the source imports. The two standalone proof
files contain no imports. Their reader uses Lean to invoke the kernel.

| Replay | Submitted declarations | Theorems | Additional recursors |
| --- | ---: | ---: | ---: |
| Selection from F | 11,004 | 7,997 | 233 |
| Characterization of the relational test | 4,332 | 3,084 | 84 |
| Explicit obstruction | 12,057 | 8,746 | 242 |
| Combined | 12,200 | 8,868 | 243 |

[The local inventory](theorems.json) covers 15 modules, 56 written
theorems and the proof generated for flag_function. There are five
written definitions and three generated pattern matchers. The definitions
are [PairedRun and Meets](FibreRun.lean#L38), [FrameTest](FibreFrame.lean#L39),
[flag_function](FibreRead.lean#L82), and the auxiliary
[InhabitedReadings](FibreThree.lean#L37). The latter occurs in the
comparison with the previous formulation. Both the main proof and the
relational equivalence avoid the earlier scalar criterion and the
concrete field model. The [control checks](probes/Scope.log) disclose
four older theorems that still use the three standard Lean axioms.

[record_return](FibreEntry.lean#L46) records the original and returned
tests in each table, together with the recovered recurrence and level
results. The combined audit checks separate membership proofs for all
8,868 theorems in each of two settings, the fixed incomplete model and
conditionally every whole realization. The kernel checks the original
theorem first. Recording an implication leaves its premises in force.
The Lean kernel and its rules remain trusted.

From this directory, inspect the exact statements or follow a dependency.

```sh
python3 -B probes/query.py Fibres.select_function
python3 -B probes/query.py Fibres.FrameTest --list
python3 -B probes/query.py Fibres.select_function --to Fibres.probe_partner
```

The first command below needs only the proofs folder, Python and the
matching Lean 4.29.1 toolchain. Set FIBRES_LEAN_ROOT to the toolchain
directory if needed. It checks digests, expands one proof at a time into
a temporary directory, and replays it with the standalone reader. The
second command verifies the [checkpoint](checkpoint.json) including two
fresh builds and inherited inputs. The third also regenerates the
inventory, replays the files and compiles a further fresh build.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```
