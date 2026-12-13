# What a single graph determines

A point pair is an input to a comparison. The output is a label on the same
carrier. The formal datum $K$ is a table of these comparisons with the
[site and test conditions](../work-native-polar-transport/NativePolarTransportDatum.lean).
The relations below use the whole table, including its labels.

## How the measurements generate arithmetic

Take the zero contacts of $K$ in either direction as incidence. Projective
shifts and scales give the directed factors $F_{xy}$. The
[geometric construction](../work-native-factors/factors.md) derives
the unique compact readings $q,t$ by the ordered equations

$$
 t(F_{xx}F_{yy})=F_{xy}F_{yx},\qquad t+q=1.
$$

Here $q$ is quadrance and $t$ is the complementary reading called spread
in this development. They give $(0,1)$ on the diagonal and $(1,0)$
at contact. The opposite metric has its own denominator condition.
In Lean the equations express proved properties of geometric relations.

Keep only one of the two compact graphs, called $A$. The
[opposite-pair proof](../work-native-antipode/antipode.md) recovers
incidence and the unit from $A$. Applying the projective operations
to that relation and unit gives the two readings again, addition,
subtraction, ordered multiplication, generated powers, conjunction and
disjunction on the two scalar bits and a unique two-sided inverse of
every nonzero scalar. All operations are specified by their input and
output relations. This is a reconstruction on the original carrier.

## Which symmetry recovers the full kernel?

Ordinary symmetry of $A$ means that $A(x,y,z)$ implies $A(y,x,z)$.
Under the factor geometry and complete measurement hypotheses this
[equivalently tests centrality of scalar norms](../work-native-antipode/NativeAntipodeCriterion.lean).

For a different test, draw the directed compact form $H$ from the incidence
and unit recovered from $A$. [ReversibleReading](NativeGraphReversal.lean)
asks for a total, onto relation $D$ on the carrier such that

$$
 D(x,u)\land D(y,v)\quad\Longrightarrow\quad
 \bigl(H(x,y,z)\iff H(v,u,z)\bigr)
 \quad\text{for every }z.
$$

The order of the two arguments reverses and the label remains unchanged.
The same relation must work throughout the table. This is an existence
statement. The definition supplies no particular transformation.
Under the earlier geometry and projection hypotheses Lean proves

$$
 \text{reversibility of }H
 \iff \text{commutativity of the decoded product}
 \iff \exists K,\ \mathrm{Measures}(A,K).
$$

The path goes through the [joint factor tests](../work-native-factors/NativeFactorsGeometry.lean).
The first equivalence uses the exchange of the directed form and the
actions of centred parallel maps. The second uses reconstruction of
a kernel in one direction and recovers the exchange from any successful
measurement in the other. Proving these equivalences does not establish
that an arbitrary measured-pair symmetry supplies such a reversal.

## Testing a proposed table

[CompleteReading](NativeGraphComplete.lean) tests three conditions.

* Apply the factor geometry tests to the incidence detected in $A$.
* Require the entire graph $A$ to coincide with either the quadrance
  or the spread graph of that geometry.
* Require reversal of the directed form as above.

The recognition test takes no pre-existing $K$, product or cubic kernel.
It still uses the projective constructions. Its joint hypotheses include
contact reproduction, row and column tests, transport and a consistent
projection. The proof identifies the unit and origin uniquely within
admitted presentations. The transverse mark may vary.

[GraphKernel](NativeGraphReversal.lean) evaluates the previous signed
dual formulas on the recovered incidence and unit. They use the cube
of the compact form and the existing reciprocal convention on the
opposite side. The exponent and sign convention belong to this formula.
The argument here does not select the cubic formula from arbitrary
invariant label functions.

For fixed marks, [datum_of_reading](NativeGraphDatum.lean) proves

$$
 \mathrm{Datum}(K,e,f,o)\iff
 \exists A,\ \mathrm{CompleteReading}(A,e,f,o)\land
 K\simeq\mathrm{GraphKernel}(A,\mathrm{true}).
$$

Agreement is pointwise. Starting from the right, the reversal supplies
the product law and the regeneration theorem produces both partners,
including the datum. Starting from the left, use either compact projection.
The stronger forward result in `datum_bootstrap` supplies both projections
with all the conclusions of `GraphSolution`. Its short reverse direction
extracts the datum already present in the partner conclusion. The separate
recognition equivalence above has no such partner premise.

The theorem `graph_fold` repeats recovery through either reconstructed
graph. Every table measured by the same graph agrees with $K$.
Uniqueness across unrelated graphs or carriers and exclusion of the null
solution remain open. The full complex realization and the coverage and
settlement conditions for the closed drawings also remain separate issues.

The supported-level result records these implications and their hypotheses.
A report of zero named axioms in Lean certifies a dependency property.
Lean's formation rules, inference rules and kernel remain in use.
