# Recovering a contact unit and both adjoint signs

The starting datum in this calculation is a binary incidence relation on a type with an origin and two working marks. The first mark need not be normalized. The [input inventory](paired-basis.md) expands the entire premise. The [proposition inventory](paired-inventory.md) gives each new Lean statement and links to its proof.

## A unit from one two-step motion

Write `Q x y` for incidence. A [trial](PairedRecoverPivot.lean) is a pair of total, onto relations \(M,N\) on the points. The partner \(N\) preserves which lines a point lies on, up to equality of incidence rows. For any arrows \(x \mapsto u\) of \(M\) and \(y \mapsto v\) of \(N\), every dilation of the second input gives the same incidence test before and after the motion. The first relation has two successive arrows

\[
e \longmapsto z \longmapsto a.
\]

The [starting condition](PairedRecoverBuild.lean) retains the following eight geometric conditions.

1. The designated origin has an empty incidence row.
2. Incidences from the working pencil reverse.
3. Each point on the pencil is distinguished by its row.
4. Any row missing both axes is an origin row.
5. A symmetry exchanges the axes and fixes the specified corner lines.
6. Every point can be moved onto the working pencil with the fibre condition in `Homogeneous`.
7. A slide preserving the second-axis readings takes the origin to the working mark.
8. Every point has a representative for its readings on the working pencil.

Two further conditions concern the **same class of trials**.

9. Every nonorigin point on the pencil is the endpoint of some trial from \(e\).
10. At least one trial has \(Q(e,a)\) and \(\neg Q(z,z)\).

The last condition tests the actual intermediate point. It supplies an occupied comparison and rules out the wrong sign in the square calculation. The endpoint and intermediate point need no prior names. These ten conditions are a sufficient presentation. There is no proof of their independence or minimality.

[The pivot proof](PairedRecoverPivot.lean) uses the identity dilation to read ordinary incidence and then recovers the parallel moves needed to build the projective frame. In [the arithmetic proof](PairedRecoverCentre.lean) the repeated first relation acts by multiplication by \(a\). The transported partner column reads a scalar \(k\) satisfying

\[
ak=1,\qquad (ax)k=x=(xa)k.
\]

Cancellation yields \(ax=xa\). Each intermediate point gives \(z^2=a\), so coverage supplies square roots on the whole axis. [The converse](PairedRecoverSplit.lean) makes this restriction explicit. In a recovered frame with an edge and no axial loops, trial coverage is equivalent to commutation together with the earlier contact repetition law.

[The sign proof](PairedRecoverTrial.lean) shows that for the trial in condition 10,

\[
a^*=a,\qquad z^*=-z,\qquad z^2=a.
\]

The norm of \(z\) has the same square as \(a\). The equal sign would give \(Q(z,z)\), so the opposite sign holds. The proof derives `ContactUnit Q z` and a transverse point \(c\) with `Start Q z c o`. The observed point \(z\) itself can serve as the new unit. The absence of self-incidence then holds at every point. This fixes a relational normalization. The physical length of a unit and the choice of orientation remain separate questions.

## The operators on a normalized return

Here the starting mark is already normalized by `ReturnsAt K e f o`, and \(Q=\mathrm{Links}(K)\). For this part only one trial with \(Q(e,a)\) is needed. [The midpoint theorem](PairedRecoverEntry.lean#L55) shows that if one such trial exists, the set of all possible intermediate points consists of exactly two distinct points \(z,-z\). Their adjoints exchange them. In particular an identity scalar involution is incompatible with this observation.

[The operator theorem](PairedRecoverEntry.lean#L66) gives a code \(i\) representing the observed \(z\), with \(i^*=-i\) and \(i^2=-1\). For the recovered spatial pairing \(h\) and every direction \(v\), the [two generators](OrderedBase.lean) are

\[
B_v(t,x)=(h(x,v),tv),\qquad C_{iv}(t,x)=(-h(x,iv),t(iv)).
\]

| Generator | Positive Hermitian form | Indefinite Hermitian form |
|---|---|---|
| Hyperbolic boost \(B_v\) | Self-adjoint | Skew-adjoint |
| Compact generator \(C_{iv}\) | Skew-adjoint | Self-adjoint |

The entries refer to the two [explicit forms](JointBasics.lean). Equality is equality of recovered scalar codes. The same phase works for all directions, including the ordered product identities

\[
C_{iv}=iB_v,\qquad C_{iv}B_w=B_vC_{iw},\qquad C_{iv}C_{iw}=-B_vB_w.
\]

The theorem also proves the [joint trace condition](JointTrace.lean) for each nonzero direction. The signs concern generators in the compact and hyperbolic models. Classifying the complete analytic spaces as the unique complex pair would require more.

## What is recovered and what remains open

* [`pr_build` and `pr_iff`](PairedRecoverBuild.lean) recover the compact cubic and its reciprocal partner and identify the input up to existence of marks with exact return plus the finite motion history law. Uniqueness up to agreement applies in the [least comparison class](ContactLeast.lean) for fixed recovered marks.
* [`pr_exists`](PairedRecoverEntry.lean) supplies an unconditional instance using a previously constructed model. The general construction and the two concrete examples have separate dependency checks. The recovery avoids the four-family classification.
* [`pr_returned`](PairedRecoverEntry.lean) identifies trial coverage on a returned table with the [history law](ScriptSignHistory.lean). Exact return alone does not imply it. [`pr_heat_miss`](PairedRecoverHeat.lean) gives a model satisfying return, the specified expansion, continuation, positive reproduction and asymmetry that still misses the cycle. [`pr_heat_sample`](PairedRecoverHeat.lean) locates one point at which a single odd/even response would suffice for the cycle. These are statements about the formal response and expansion predicates.
* [`pr_record`](PairedRecoverEntry.lean) records the input, recovered frame, history and recording rule at all finite depths. Recording uses a proof of the statement. A conditional theorem retains its premise. This does not discharge the original geometric conditions for an arbitrary relation or derive Lean's logical rules from membership.

## Audit

The primary source contains 10 new modules with 47 theorems and three definitions. All 50 declarations have empty axiom lists. The [combined replay](paired-replay.log) checks 19,189 declarations including 14,036 submitted proofs. It starts with zero imports at trust level zero, checks the transitive dependencies and rejects a deliberately corrupted proof. Each theorem is then checked under three recording rules. The finite-depth rule is universal under `WholeComparison`. The primary replay excludes Mathlib, Drk, the separate energy laws and the family search.

The [historical table](paired-history.md) accounts for 7,343 distinct theorem names from 42 reports. Of these, 4,269 occur in the primary replay and a separate [energy replay](energy/README.md) adds 36. A further [320 historical theorems](legacy/README.md) have axiom-free proof terms that include Mathlib and Drk declarations. That supplement is isolated. The [remaining 2,718 names](remaining-axioms.md) have nonempty historical axiom lists. For 302 of them, only the proof introduces axiom dependencies. These counts include generated helpers. The diagnostic lists 37 names to inspect after filtering helper names. For 2,416 the current type already uses an axiom through its dependencies. Proof counts in different replays overlap.

See [primary evidence](paired-audit.json), [all primary types](paired-closure.json), [historical comparisons](candidates.json) and [source build results](paired-modules.json). The term inventory counts generated recursors separately. The original proof environment is used for elaboration. The empty kernel replay checks the submitted proof terms independently of the imports used to elaborate them. Lean's type theory and kernel remain the foundation.

## Checks

From this directory run `python3 -B check_paired.py` to verify saved evidence offline. Use `--pack` to create the checked archive. The archive contains source and evidence. Fresh elaboration requires the original sibling projects and Lean 4.29.1 installation named by `lean.sh` and `lean_path.txt`. The independent module build uses the previously built local modules. The combined replay reads the 445 local Lean sources directly.

```sh
ulimit -s 65520
python3 -B verify_paired.py
python3 -B history_candidates.py
python3 -B history_signatures.py
python3 -B replay_paired.py
python3 -B paired_basis.py
python3 -B paired_inventory.py
python3 -B paired_history.py
python3 -B energy/replay_energy.py
python3 -B legacy/replay_legacy.py
python3 -B remaining.py
python3 -B check_paired.py
```
