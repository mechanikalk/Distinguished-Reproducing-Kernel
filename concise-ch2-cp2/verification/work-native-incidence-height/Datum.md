# The state, its geometry and exact reproduction

## Proposed wording

A state \(\Sigma\) has points and relationships. Its geometry is the full comparison relation among those points. Write \(K(x,y,z)\) when comparing \(x\) and \(y\) produces \(z\). A change of state must reproduce every comparison with its label fixed, under the identifications supplied by the same construction.

For a transformation with point correspondence \(D\), the label-preserving condition reads

\[
D(x,u)\land D(y,v)\quad\Longrightarrow\quad
\big(K_\Sigma(x,y,z)\ \longleftrightarrow\ K_{\Sigma'}(u,v,z)\big)
\quad\text{for every }z.
\]

When \(D\) is the graph of a function \(g\) and each comparison has a unique value, this says \(K_{\Sigma'}(gx,gy)=K_\Sigma(x,y)\). For two presentations on the same points, exact agreement is [`Agree`](../work-native-projective-closure/NativeSeedReturn.lean). For a motion of one table, [`Transport`](../work-native-pencil-orbits/NativePencilOrbitData.lean) requires totality, surjectivity and preservation of labels.

This describes what it means to keep the comparisons. It does not specify how the new state is generated. The [`WholeComparison` test](../work-native-total-comparison/NativeTotalCompare.lean#L46) places additional requirements on how the entire table is read back. Identity of a table with itself does not discharge that test.

## What the symbol means

In \(\mathcal K(\Sigma)=K\), the calligraphic letter denotes a rule and plain \(K\) denotes its value. Equivalently, write \(K_\Sigma\) for the geometry of the state. This notation is appropriate once the state determines the labels. \(K\) has the type of a comparison relation. It is not a point. A record of the state may store the relation, but storage is unnecessary if it can be recovered. Its symmetries form yet another object.

For an **unmarked** state, a more precise starting notation is a relation

\[
\mathrm{Realizes}(\Sigma,K).
\]

In the tested incidence description \(\Sigma=(X,Q)\), this is `Solution Q K`. [The Lean equivalence](NativeIncidenceHeightState.lean#L69) gives

\[
\mathrm{Solution}(Q,K)\iff
Q\equiv\mathrm{Links}(K)\ \land\
(\exists e,f,o\ \mathrm{OrbitSource}(K,e,f,o))\ \land\
K\equiv\mathrm{HeightTable}(K).
\]

This expression keeps all constraints together. It makes no selection of a preferred representative. [Existence of such a table](NativeIncidenceHeightState.lean#L81) is equivalent to the earlier [joint admissibility test on the incidence](../work-native-state-symmetry/NativeStateSymmetryTests.lean#L28).

## What fixes the unit

* **Given the full returning table**, `AtUnit K a` tests whether \(a\) is the diagonal label at an incidence origin. [Every returning frame](NativeIncidenceHeightState.lean#L111) has the same origin and unit. Neither is passed to `WholeComparison K`.
* **Given only admissible incidence**, [two different fixed tables](NativeIncidenceHeightState.lean#L56) can have different units. They correspond when the same relation carries both inputs and the output. This is a change of presentation. It does not preserve the original output labels pointwise.
* **Given incidence with a compatible unit**, [the terminal reading](NativeIncidenceHeightState.lean#L40) constructs the table using \(Q,e\) alone. Its proof of validity uses `Start Q e f o` and the earlier comparison with `Build`. [Two realizations of the same incidence agree pointwise exactly when their units agree](NativeIncidenceHeightState.lean#L51).

For a fixed table satisfying exact return, [`ReturnsAt.scale_only`](NativeIncidenceHeightState.lean#L95) shows that multiplying every output by \(c\) can preserve the table only when \(c=e\). At the origin the output is \(e\). Its rescaled value is \(ce=c\). Exact preservation and uniqueness of the output force \(c=e\). Conversely the unit preserves every label. This uses the recovered multiplication inside the chart. It does not calculate any candidate's analytic normalization factor.

## What fixes the dimension

[`WholeComparison.unit_and_axes`](NativeIncidenceHeightDimension.lean#L32) gives the unit and the two-coordinate result from the same exact return hypothesis. Each point has two radial coordinates. Every pair occurs. Equality of the pair is equivalent to agreement of the incidence rows. A point indistinguishable from the origin on both axes is the origin. The theorem classifies incidence rows. Inferring equality of arbitrary points from equality of their rows would require a further argument.

Independently, the incidence has two distinct points with a common neighbor (a fork) and no two distinct points with two distinct common neighbors (a box). These facts already follow at the source stage. [Three successive restrictions and no fourth](NativeIncidenceHeightDepth.lean#L46) give the terminal degree. Degree three and two coordinates answer different questions.

The direct [two-coordinate proof](NativeIncidenceHeightDimension.lean#L16) uses an orbit source and does not pass through the earlier cubic or signed dual. The implication from `WholeComparison` uses the earlier return machinery, which includes both. This distinction matters when asking whether the datum independently forces the cubic.

For the earlier finite-dimensional orthogonal chart family, [the diagram calculation](../work-native-intrinsic-incidence/NativeDiagramRanks.lean) identifies a fork with \(m\ge2\) and a box with \(m\ge3\). Thus any such chart realizing these rows has \(m=2\). The [optional verification](compare_model.py) checks the precise implication for a relabeling of the incidence on points. This comparison with the completed scalar model uses `propext`, `Classical.choice` and `Quot.sound`. None occurs in the native proof of `unit_and_axes`. The comparison supplies no existence proof of the model.

## Remaining question

Can the state alone generate the productive transformations and their comparison rule? The present formalization can start with [the incidence requirements](../work-native-state-symmetry/state-symmetry.md) or the full table test. A derivation of either set of requirements from the primitive transformation of the whole state remains open. In particular, the Lean relation on tables does not yet model every piece of the proposed evolving state or identify its analytic closure transform.
