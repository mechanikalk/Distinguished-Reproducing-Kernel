# What if the measure and the composition rule must return too?

**The joint condition fixes the weight of each site in the finite model. It leaves the three geometric requirements unproved, and Lean gives counterexamples to each of them.** The reason is concrete. The rule can fix how often a site contributes to a comparison without supplying any of the missing sites required for a grid.

The phrase “the rule reproduces itself” needs a mathematical meaning. Three tests give different information.

| What must survive an event? | Result |
| --- | --- |
| Relabel all the sites and preserve the rule on every pair of tables | For the selected six-site kernel, the only compatible local rule gives every site weight one. |
| Rebuild the rule by inserting the test “is this the same site?” at every join | Every positive mass is forced to one. Exactly four joint solutions remain on the six sites. All fail the geometric test. |
| Insert K itself at every join, with equality required on all input tables | In the finite weighted model K must be diagonal. This contradicts the proposed geometry. |

The second and third tests are candidate meanings of self-reproduction. The original datum alone leaves that choice open.

## Start with six sites and let the masses vary

There are two sides of three sites each. A relation can distinguish agreement of side and agreement of column.

```text
          a    b    c
side A   Aa   Ab   Ac
side B   Ba   Bb   Bc
```

The move exchanges A and B in each column. It is the only nonidentity map commuting with every symmetry of the two primitive relationships. The [earlier analysis](README.md) derives the possible comparison values. In the solution with one negative comparison in each row, the first row is

$$
\left(\tfrac12,0,0,-\tfrac16,\tfrac13,\tfrac13\right).
$$

For a first experiment keep this K fixed, and give each site its own unknown mass. Lean finds **every** assignment for which composing K with itself gives K.

| Sites | Mass per site |
| --- | --- |
| Aa, Ab, Ac | \(u\) |
| Ba, Bb, Bc | \(v\) |

The sole equation is \(u+v=2\). For example, \(u=1/2\) and \(v=3/2\) work. A mass that returns under the exchange must also have \(u=v\), which forces \(u=v=1\). The same conclusion follows if the composition rule respects the exchange for every pair of input tables. Testing a single joining site reads out its mass.

[Weights.lean](Weights.lean) proves `weight_family`, `weights_iff` and `compose_transport_iff`. This first experiment holds K fixed. Below, K, the measure and the composition rule are all unknown at once.

## Where does the composition formula come from?

Call the binary rule C. For each output entry \((x,y)\), allow one common pairing of row \(A(x,\cdot)\) with column \(B(\cdot,y)\). Assume it is linear over the rationals in each argument, and gives zero if the two lists have no site of common support. These are the **locality and linearity assumptions** in this test.

Let \(e_z\) be one at site \(z\) and zero elsewhere. Pairing \(e_z\) with itself measures the contribution \(w_z\) of site \(z\). Pairing it with \(e_t\) for \(t\ne z\) gives zero by locality. Expanding the row and column into their single-site contributions now gives

$$
C(A,B)(x,y)=\sum_z A(x,z)\,w_z\,B(z,y).
$$

[Pairing.lean](Pairing.lean) proves both directions for the six sites in `local_iff`. No weight or overall multiplier is supplied. Rational arithmetic, the common pairing and its locality are assumptions. The finite measure assigns mass \(w_z>0\) to each site, so its values on singletons determine the measure on all subsets.

## A rule that acts on itself

Join two comparisons through a site. Repeating that same site in the middle should make no difference if the two descriptions of the join are interchangeable. We test this proposal with the equality table I. For the comparison tables here, the kernel itself recognizes equality,

$$
I(x,y)=[K(x,y)=K(x,x)]=[x=y].
$$

The brackets take the values zero and one. This convention and the decision to test a repeated site are explicit. We do not assume I is a unit of the unknown operation. Let \(D_w(x,y)=w_x I(x,y)\) place the masses on the diagonal. Require the mass read from \(C(I,I)(x,x)\) to agree with \(w_x\).

The event computes all three outputs with the entering rule.

$$
\begin{aligned}
K' &= C(K,K),\\
w'_x &= C(D_w,I)(x,x),\\
C'(A,B) &= C(C(A,I),B).
\end{aligned}
$$

Require \(K'=K\), \(w'=w\) and \(C'=C\). The last equality is on **every** input pair \(A,B\). The step has no division by the size of the state, no external scale factor and no choice of a fresh measure.

To see what the condition does, follow a single site \(z\). The first join contributes \(w_z\). Inserting equality requires the next join to use that same site, so the two contributions multiply. Lean proves

$$
w'_z=w_z^2,\qquad C'=C_{w^2}.
$$

The returned masses also agree with those read directly from the rebuilt rule. The measure and rule tests therefore enforce the same equation in this model. Positivity leaves \(w_z=1\). Once this holds, the remaining equation is precisely \(K^2=K\) with each site counted once.

[Joint.lean](Joint.lean) defines `rebuild` without referring to any prescribed product or measure. The theorems `rebuild_rule`, `mass_from_rebuilt_rule`, `rule_fixed_iff` and `joint_iff` solve these conditions for finite weighted composition. The proof requires that the list of sites enumerate each site exactly once.

## Solve for all three together

[JointSelection.lean](JointSelection.lean) treats K, the mass function and C as variables. A comparison entry must identify the kind of ordered pair up to a symmetry. This stronger reading of “all relationships” distinguishes the four pair types. The theorem `all_joint_solutions` proves both directions of the classification.

| Same site | Same side only | Same column only | Neither | Incidence when K is zero |
| --- | --- | --- | --- | --- |
| 1/2 | 0 | −1/6 | 1/3 | Distinct sites on the same side |
| 1/2 | 0 | 1/6 | −1/3 | Distinct sites on the same side |
| 2/3 | 1/6 | 1/3 | −1/6 | Empty |
| 1/3 | −1/6 | −1/3 | 1/6 | Empty |

All four use the same derived masses and the same rule. Requiring a unique negative entry in every row selects the first one (`selected_joint`). This extra sign condition is unnecessary for excluding the geometry. For all four choices, `joint_obstruction` excludes the conjunction of the three requirements for every marking.

### Can the successor really supply the next event?

Yes for the first solution. The state is a presentation of the sites, with no stored measure, rule or kernel. Its comparisons give K. In this example summing each column of K recovers its mass. The rule can then be evaluated on arbitrary tables. This decoder is checked against the unique joint solution for that K. The signed kernel also preserves the measure as a left fixed vector (`stationary`).

[JointHistory.lean](JointHistory.lean) checks a second calculation. The entering kernel identifies the move. The event reads the comparison table on the new presentation, then uses the entering rule and masses to rebuild all three outputs. These outputs agree with the independent readout from the successor. The proof feeds the actual outputs into the next step for every natural number of steps. Every presentation changes, the previous one is recovered after two steps, and every structural symmetry respects the whole rule and the mass. These are changes between isomorphic presentations. No physical distinction between isomorphism classes is claimed.

## Which geometric implications fail?

[JointResults.lean](JointResults.lean) tests the three implications in the paper's `LocalBook.Pressure` definition, with the common joint assumptions listed in `JointTest`. The same measure and associative rule have to return, and every symmetry must preserve the rule on all input tables.

1. **Fork implies grid.** Aa and Ab both meet Ac. Try e = Aa. A first label for Ab must meet Aa while sharing no neighbor with Aa. Both possible labels, Ab and Ac, share a neighbor with Aa. This happens at every mark. The grid cannot cover the sites.
2. **Grid implies no rectangle and the limit tests.** A separate four-site example uses two signs on each of two axes. Its composition and measure pass the same joint test. Opposite signs on one axis both meet both signs on the other, giving a rectangle. The formal grid tests hold. Some clauses are conditional on an empty row, which this example lacks. Failure of the rectangle conclusion suffices.
3. **No rectangle implies the geometric motions.** The six-site example has no rectangle. Its missing grid already prevents the required motions.

`joint_failures` records the examples. `not_derivable_joint` excludes a universal derivation, even if the marks may be chosen after the complete data are known.

## What if every composition must go through K itself?

Suppose \(C(C(A,K),B)=C(A,B)\) for every pair of tables. Set both inputs to I. With the same finite positive masses this gives

$$
w_x K(x,y) w_y = w_x I(x,y).
$$

Hence K is diagonal and \(K(x,x)=1/w_x\). With unit weights K equals I. When incidence means a zero comparison, every distinct pair is incident. An empty row would leave only a single site. The three requirements imply both an empty row and a fork of two distinct rows. They cannot hold here.

Restricting the test to tables with \(C(A,K)=A=C(K,A)\) gives a different result. On that family the insertion already holds, and associativity keeps products in the family. [ThroughKernel.lean](ThroughKernel.lean) proves these statements for the indicated domains.

## What remains open

The issue for the paper is **which comparisons the state must be able to realize**. The equality insertion test fixes the contribution of every existing site. A grid also requires a site with specified relationships to other sites. These two demands have different consequences.

The bare datum does not yet determine the local pairing assumptions, the equality insertion test, or why zero should encode incidence. Nor does this finite calculation construct a continuous geometric measure or establish the full joint physical realization. The two insertion tests show why specifying the domain of the rule matters before drawing a geometric conclusion.

The [verification instructions](README.md#reproduce-the-check) cover the complete investigation.
