# What has been selected?

For a fixed admissible incidence and unit, the two signed kernels are determined entry by entry. Across presentations, either signed kernel determines its partner. For a fixed incidence with the unit left free, all accepted pairs are related by a single change of names preserving the incidence. On the original names the tables can differ.

## The remaining selection problem

The strongest reduction is [tn_remaining](ReturnTurnCriterion.lean#L93). Suppose \((Q,e,K,L)\) and \((R,a,C,F)\) are solutions in the sense of `rf_solution`. Their point types may differ.

* A **bridge** is a relation between the two point types that is total in both directions and preserves and reflects the binary incidence on corresponding points. Multiple names for one row are allowed.
* To **carry a table**, a correspondence must preserve and reflect its ternary relation on every corresponding triple. The third place is the value.
* \(R^{\rm opp}\) is the other polarity recovered from \(R\) by reversing the second argument with respect to its origin.

Lean proves
\[
\begin{aligned}
 &\exists G,\quad G: Q\longleftrightarrow R
               \quad\text{or}\quad G: Q\longleftrightarrow R^{\rm opp}\\
 &\quad\iff\quad
 \exists H\ \text{total in both directions carrying }K\text{ to }C
                         \text{ and }L\text{ to }F .
\end{aligned}
\]

The two correspondences may differ. [Aligning the units](ReturnTurnAcross.lean) can require following a given bridge by a symmetry of the target. For a **specified** total and onto relation \(G\), [tn_criterion](ReturnTurnCriterion.lean#L83) gives the sharper result
\[
 G_*K=C \quad\iff\quad G_*L=F \quad\iff\quad
 \big(G: Q\longleftrightarrow R\ \text{or}\ G: Q\longleftrightarrow R^{\rm opp}\big)
 \ \land\ G(e,a).
\]
Here \(G_*K=C\) abbreviates preservation and reflection on all corresponding triples. The proof [reconstructs incidence from the table](ReturnTurnLinks.lean), then [recovers the unit and the other table](ReturnTurnPair.lean#L49). In particular [either table determines the other on fixed names](ReturnTurnPair.lean#L87) even if the original input relations were different.

[tn_universal](ReturnTurnRecord.lean#L46) proves the equivalence between a single class of solutions under these correspondences and a single class of admissible incidences up to polarity. Neither universal assertion has been proved. Even success here would require a further identification of the resulting geometry with the complete analytic compact dual.

### Changing just the unit

On one fixed \(Q\), [tn_agreement](ReturnTurnOrbit.lean#L74) shows that either table agrees entry by entry exactly when the units agree. [tn_orbit](ReturnTurnOrbit.lean#L88) supplies one symmetry carrying the two tables and the recovered operations together. [tn_opposite](ReturnTurnOrbit.lean#L110) constructs a different admissible mark on the same relation with the same origin. [tn_closed](ReturnTurnOrbit.lean#L120) gives an unconditional example in which both tables change, while one symmetry carries them together. This freedom concerns the representative of a unit on a given set of names. The construction leaves the question of an absolute physical length scale separate.

## Which conditions select the formulas?

The [weaker marked input](ReturnTurnLaw.lean#L50) uses binary incidence \(Q\), a unit \(e\) and an origin \(o\). It has symmetry, weak row separation, an empty row, a calibrated shift, access and separation on the reference line, projection onto that line, and incidence symmetries that reach the line while reproducing comparison columns. It requires that every comparison can be made with first argument \(e\) and that one column distinguishes \(e\) on that line.

The [input inventory](turns-inputs.md) gives the underlying tests for the stronger law. In the weaker input, replace the common dilation test by
\[
  \big(\exists b,\ \forall z\text{ on the line of }e,\ (e,b)\sim(z,b)\Rightarrow z=e\big)
  \ \land\ 
  \big(\forall x,y,\ \exists v,\ (x,y)\sim(e,v)\big).
\]
Here \(\sim\) compares ordered pairs using the elementary projection changes and the common value of the diagonal. This input is [equivalent to the earlier existence of a Start frame](ReturnTurnLaw.lean).

On this input [tn_choice](ReturnTurnChoice.lean#L45) proves existence and uniqueness of both readings. A response must be total with neutral origin, respect agreement on live projections, satisfy the incidence adjoint test under swapping the inputs, and collapse comparisons at a contact. The reproduction rule is applied twice, with the opposite displacement and inverse reading on the partner side. These are the definitions under test. No response is supplied in the hypothesis and no exponent occurs in the rule.

In the recovered arithmetic, writing \(h\) for the pairing, the two formulas are
\[
       K_+(x,y)=(1+h(x,y))^3,\qquad
       K_-(x,y)=\operatorname{inv}_0\big((1-h(x,y))^3\big).
\]
The reciprocal is genuine for nonzero arguments and uses the empty reading at zero. [tn_degree](ReturnTurnChoice.lean#L57) constructs the opposite of \(e\) and tests the two natural exponents independently at this pair of observations. The only possible pair is \((3,3)\). This degree test applies to natural powers of the recovered form. The separate characterization of admissible responses establishes the formulas without first restricting candidates to powers.

[tn_extra](ReturnTurnChoice.lean#L70) shows exactly what the stronger marked law adds on the recovered plane. Every axial scalar has a square root. [tn_boundary](ReturnTurnChoice.lean#L83) gives a growing example with a uniform unit, the specified thermal response at every point and both readings, in which the stronger law fails. The example tests the weaker conditions. It does not refute uniqueness under the full simultaneous constraints.

## Why testing one column at a time suffices for turns

For an incidence symmetry \(D\) the [column test](ReturnTurnColumns.lean#L43) is
\[
      \forall v\ \exists y\ \forall x,u,\qquad D(x,u)\ \Rightarrow\ (x,y)\sim (u,v).
\]
One input column must work for the whole output column. The test contains no quantifier over paired motions. [Reach](ReturnTurnCommute.lean#L46) requires such symmetries to take each point to the reference line.

1. [Paired motions](ReturnTurnAction.lean) in the first position preserve comparison equivalence.
2. [The calibrated column](ReturnTurnPin.lean) separates aligned rows, including the empty case.
3. [Transport to the reference line](ReturnTurnCommute.lean#L68) then forces the symmetry to commute on rows with the first member of every paired motion. This recovers the full turn condition. [Projection](ReturnTurnProjection.lean) also supplies the contact or silence alternative.
4. [The converse](ReturnTurnLaw.lean#L92) uses the recovered plane to show that all the original turns have the column property.

These results replace two tests with equivalent ones in context. They leave the existence of the required symmetries, the other ambient conditions and the justification of the observation procedure from primitive reproduction open. No classification into four families enters the argument.

## Verification

[The statement inventory](turns-inventory.md) lists 47 theorems and six definitions in 13 modules. Every new declaration has an empty axiom list. [The replay log](turns-replay.log) covers 9,121 submitted declarations including 6,925 proofs and 105 additional generated recursors. All 9,226 checked at trust level zero in an initially empty environment. The checker also rejected a corrupted proof. The replayed dependency closure uses no Mathlib, project axioms, opaque declarations, quotient primitives, placeholders, classical choice, propositional extensionality or Quot.sound.

[The audit](turns-audit.json) traces these sets of declarations, counting each root and its dependencies.

| Key | Count | What is checked |
| --- | ---: | --- |
| `weak` | 39 | Input for the formula proof |
| `basis` | 40 | Stronger simultaneous test with 20 definition bodies and three structures |
| `plain` | 32 | The response condition and the two candidate readings |
| `chain` | 89 | Derivation of a turn and the contact or silence alternative before recovering a plane |
| `readings` | 1,980 | Direct formula proof using the weaker input |
| `operators` | 7,142 | Degree, calibration, change of mark, universal criterion and recording |

The first three sets contain no arithmetic, power, old turn test or final kernel formula. The turn proof uses the conclusion being proved in its statement. It uses no reconstructed arithmetic, plane or common dilation. The direct formula proof uses recovered arithmetic and earlier geometry, including ev_relay. It excludes the converse construction and earlier stopping conditions including JointRead, JointStop, Scan, FullReply and ReturnsAt. Other equivalence, comparison and degree proofs use earlier machinery.

[The recording theorem](ReturnTurnRecord.lean#L63) includes the comparison between solutions and the turn and formula tests at arbitrary finite recording depths. Recording uses a proof of each assertion. It does not remove a hypothesis by recording it, and inference still relies on Lean's rules. [The historical ledger](turns-history.json) is unchanged with 4,908 of 7,343 entries accounted for and 2,435 outstanding. The new results are tracked separately.

Run the offline integrity and inventory checks in this directory with

~~~sh
python3 -B check_turns.py
~~~

For fresh elaboration and independent kernel replay, use the local Lean 4.29.1 toolchain and compiled predecessors listed in [lean_path.txt](lean_path.txt).

~~~sh
ulimit -s 65520
python3 -B replay_turns.py
~~~
