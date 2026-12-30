# Which families can be built by multiplication?

[The four minimal families](../sectors/README.md) are characterized by preservation under every common motion of the two kernel faces. That result leaves two questions.

* Does one of these families have a special role in building the others?
* Does a normalized exchange profile determine an action on the actual sections, even away from the measured diagonal?

[The public theorem](ParticleOperatorReturn.lean) answers both for the compact column span at **every** admitted unit. It starts with the one positive entry and two local equalities of [polar_select](../../polarization/RHPolarSelection.lean). The argument uses the recovered operations and the original unit throughout. [The closed example](ParticleOperatorModel.lean) realizes the entire conclusion on one relation.

## A product test that uses no response labels

A [variable family](ParticleOperatorProduct.lean) is a minimal live invariant subspace containing some section that reads blank at the origin and is live somewhere. For such a family, ask whether it contains a live pointwise product of members of two variable families. The factors may come from the same family. Requiring a live product excludes the blank section. Excluding constant factors prevents multiplication by the unit from deciding the test.

**Exactly one variable family contains no such product.** It is the family of order one. The test mentions neither the order nor an exchange operator.

1. A section of order zero takes its reading at the origin everywhere, by scaling the input by zero. Thus each variable family has positive order.
2. [Multiplying the scaling laws](ParticleOperatorProduct.lean) shows that the order of any existing live product is the sum of the factor orders. Uniqueness of the order and the recovered count arithmetic exclude the unit as such a sum.
3. [The column at the unit](ParticleOperatorPowers.lean) supplies simultaneous witnesses. Writing $u$ for the pairing with the unit, the four parts of that column read $1,3u,3u^2,u^3$. Undo the two factors of three with the recovered inverse. The resulting sections $F,G,H$ all read one at the unit and zero at the origin. Lean checks $FF=G$ and $FG=H$ at every point. Thus the families of orders two and three each contain a live product. These cases exhaust the remaining variable families by [the earlier classification](../sectors/ParticleFourAtoms.lean).

Each witness generates its whole family under linear combinations and shared motions by [particle_generate](../sectors/ParticleGenerate.lean). The result concerns generation of families. It does not say every section factors individually, or that arbitrary products stay inside the cubic span.

## What a shared operator can distinguish

[SharedOperator](ParticleOperator.lean) asks for a total, single-valued linear action on the compact span commuting with every simultaneous motion. Equality of outputs is agreement of their evaluation graphs. The test prescribes no action on an individual family.

[The classification](ParticleOperatorClass.lean) proves that these are exactly the operators that multiply the four homogeneous parts by four scalar rows. **All four rows may be chosen freely** at this stage. The [scalar theorem](ParticleOperatorScalar.lean) shows that within any minimal family every member has the same multiplier. A live evaluation fixes it uniquely.

The proof uses two consequences of the same shared symmetries.

* [The unit column is cyclic](ParticleOperatorAgreement.lean). Each of its four parts is live, so any invariant subspace containing this column contains the whole span. Applying this to the subspace where two operators agree shows that one common output on the unit column determines the operator.
* [The image of the unit column](ParticleOperatorUnit.lean) is fixed by the motions fixing the unit. [Four transverse phases](ParticleFixedChart.lean) force each homogeneous part of that image to be a scalar multiple of the corresponding original part. The proof then [builds the full action](ParticleWeightedOperator.lean) and uses cyclicity.

## From diagonal measurements to the whole operator

[OperatorRead](ParticleOperator.lean) compares the image of a column at its label with the original diagonal. In scalar notation this is

$$
K(x,x)\,R_T(x)=(T K_x)(x).
$$

[One common reading on each attained shell](ParticleOperatorProbe.lean) is necessary and sufficient for two shared operators to agree on the entire span. The proof uses [the actual normalized column readings](ParticleOperatorRead.lean) and the earlier separation of measured coefficients.

[OperatorMode](ParticleOperatorLift.lean) asks for agreement of those diagonal readings with a unit-normalized [exchange mode](../exchange/README.md). Every such profile has a lift. Two lifts agree on every section exactly when their labels agree as rows. Thus each of the four labels determines a unique operator. The critical observation fixes the transfer factors, and the thermal report pairs give the label through the successor equation. [The product test and the count calculation](ParticleOperatorCounts.lean) single out the same family at label three.

| Order | Product test | Single reports | Paired reports | Label of associated operator |
| ---: | --- | ---: | ---: | ---: |
| 0 | Constant | 1 | 1 | 0 |
| 1 | Variable, no live product | 2 | 4 | 3 |
| 2 | Contains $F^2$ | 3 | 9 | 8 |
| 3 | Contains $F^3$ | 4 | 16 | 15 |

An associated operator acts on **all** four families. For example, in the exact rational rendering the label-three response has multipliers $(1,1/2,0,-1/2)$. Its label is not its multiplier on the order-one family. [External arithmetic tests](test_operators.py) solve the exchange equations and check interpolation. They provide no inputs to Lean.

## Scope

Linearity, simultaneous symmetry, normalized exchange and pointwise multiplication specify questions about objects in the recovered solution. The proofs quantify over the candidates and supply witnesses. They do not establish that these tests characterize every physical state or that pointwise multiplication represents physical composition. A unique family under this product test does not by itself give a list of elementary particles, their masses, spins, charges or interactions.

## Verification

From the separate compact-dual copy run the saved checks with

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B particles/sectors/check_sectors.py
python3 -B particles/sectors/test_sectors.py
python3 -B particles/operators/check_operators.py
python3 -B particles/operators/test_operators.py
```

[The checker](check_operators.py) compares the earlier inventories, checks the binder domains against the locked datum, and tests the dependency paths. The examples are isolated from the general theorem. [The tests](test_operators.py) also insert spurious assumptions and remove proof dependencies to check that the audit rejects them.

To rebuild the 17 new modules using 292 matching prepared upstream modules and replay both proof closures, run `python3 -B particles/operators/check_operators.py --prepared`. For a rebuild of the upstream packages as well use `--replay`. Both use the [parent package's compiler and proof data](../README.md#verification-of-the-scaling-and-shell-results) under the single-worker guard.

### Recorded result

The [replay log](../../verification/particle-operators/replay.txt) records empty axiom reports for 33 theorems and seven definitions. The kernel checked all three binder domains against `polar_select` and rejected a corrupted existence proof. The guard capped allocation and resident memory at 9,536 MiB. The highest observed resident memory was 968,672 KiB. Three zero readings occurred as individual workers exited.

| Proof closure | Declarations | Theorems |
| --- | ---: | ---: |
| Public operator theorem | 3,716 | 3,076 |
| Combined general replay without host natural numbers or field model | 3,795 | 3,146 |
| Full replay including closed examples | 7,056 | 5,596 |

The general argument uses the earlier [chart theorem](../rank/README.md) and thermal support results on which coordinate positions can be nonblank. The dependency audit checks that the operator classification and product criterion do not use paired report counts, response labels or exchange modes. These enter the subsequent comparison. The closed example uses the earlier `polar_closed` construction, which has a separate natural-number dependency. Empty axiom reports still rely on Lean's type theory and proof checker.
