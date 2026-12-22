# How many coefficients can a compact section carry?

[The rank theorem](ParticleRankReturn.lean) compares the compact column span, the [thermal count](../../thermodynamics/ThermalShellProjection.lean) and the [adjacent exchange](../exchange/README.md) at the same admitted unit. It starts with the three inputs of [polar_select](../../polarization/RHPolarSelection.lean). The two coordinates of a point, the admissible scaling orders and all counts are outputs.

Write $a,b$ for the coordinates of the input point in the returned frame. A scaling order $j$ means that scaling the point by $s$ scales a section value by $s^j$. In the following table a free coefficient means any recovered scalar row can be prescribed, independently of every other entry.

| Order $j$ | Terms in the section | Free coefficients $h$ | Paired reports $c$ | Exchange label $\ell$ |
| ---: | --- | ---: | ---: | ---: |
| 0 | $1$ | 1 | 1 | 0 |
| 1 | $a,b$ | 2 | 4 | 3 |
| 2 | $a^2,ab,b^2$ | 3 | 9 | 8 |
| 3 | $a^3,a^2b,ab^2,b^3$ | 4 | 16 | 15 |

The numerical table abbreviates the intrinsic equations $h=j+1$, $c=h^2$, $\ell+1=c$. [The census](ParticleRankCensus.lean) supplies an actual normalized exchange mode with this label. There are **ten independent scalar coordinates** in the entire span. The rank claim here is a linear coordinate description with existence and uniqueness up to row agreement. It uses no external vector space, dimension function or choice of representatives.

## Two directions of the proof

1. **Every section has this form.** [Frame coordinates](ParticleFrame.lean) exist for every input and are unique as rows. The pairing with any label takes the form $au+bv$. [Expand a column](ParticlePlaneColumn.lean) using the compact cubic and [extend the expansion](ParticlePlaneSpan.lean) through addition, scalar multiplication and graph agreement. For a pure order, [uniqueness of the ray law](ParticlePure.lean) isolates the surviving part. [The result](ParticleBlockComplete.lean) applies on the entire plane, including the axis $a=0$.
2. **Every proposed set of coefficients occurs.** Conversely, any two scalar rows $u,v$ arise from an actual label. [Vary the label](ParticleLabelSlices.lean) so that the pairing is $a+sb$. Project the column by point scaling and undo the common factor of three in the two middle orders. The resulting sections have values $a+sb$, $(a+sb)^2$ and $(a+sb)^3$. [Separate their coefficients in $s$](ParticleFamily.lean) using the unit, its negative and the two quarter turns. For instance the quadratic gives $a^2,2ab,b^2$. [Undo the recovered factors](ParticleFrameBasis.lean) and [synthesize the sections](ParticleBlockRealize.lean). This proves that mixed terms really occur in the column span.

The proof of the [direct sum](ParticleDirectSum.lean) both splits a section into unique homogeneous parts and combines any four such parts. This rules out additional relations between orders.

## What a measurement detects

[SectionChart](ParticleSlope.lean) tests the values on $(1,s)$ against a cubic in $s$. Four actual slopes determine its coefficients. [Chart completeness](ParticleChartComplete.lean) then proves agreement on the whole plane for sections of the same order. [Addition and scaling](ParticleSlotIff.lean) act on those coefficients by the recovered scalar operations.

For a mixture of orders, $a-1$ and the zero section agree on $(1,s)$ for every $s$. [SectionReadout](ParticleReadout.lean) therefore reads the scaling law at each $(1,s)$. In ordinary polynomial notation this measures

$$
 F(r,rs)=v_0+r(v_1+sv_2)+r^2(v_3+sv_4+s^2v_5)
              +r^3(v_6+sv_7+s^2v_8+s^3v_9).
$$

This is a test of proposed readings. [Realization](ParticleTen.lean) proves that every ten scalar rows pass the test for some section. [Completeness](ParticleTenComplete.lean) proves that every section has readings and that the readings distinguish its full graph. In [the closed model](ParticleRankModel.lean) two sections agree in the first nine readings at the unit and differ in the last cubic entry. The model also realizes every tuple.

## Where thermodynamics and the critical line enter

[ReportSlots](ParticleSlots.lean) checks whether each nonblank coefficient position occurs as a count-valued thermal projection on shell $j$. [The equivalence](ParticleSlotIff.lean) says that these constraints and scalar alignment are necessary and sufficient. All count-valued reports on the four shells are covered. This concerns distinct count readings, without counting the representatives of each row.

The independent [transfer test](../exchange/ParticleTransferTest.lean) uses the critical observation of the two faces to fix its three multipliers. The same measured rates give the exchange modes compared with the section ranks. The [dependency checks](check_rank.py) keep the thermal census, exchange action and spectral labels out of the coefficient calculation. They require the critical and thermal paths in the final comparison.

## Scope

*Particles as Compact Dual Modes* motivates asking whether the section ranks can be recovered. No result from the paper supplies a Lean premise. The calculation concerns the span of compact columns on the returned plane. Choosing this observable is part of the question. The proof does not classify every observable of the datum.

A particular coordinate depends on a frame. The result neither selects individual basis vectors as invariant particle states nor identifies a response eigenvalue with a physical mass. The equality between the thermal counts and the numbers of free coefficients gives a concrete test for the next step. Which distinctions between coefficients survive the symmetries preserving both kernel faces?

## Verification

Run from the separate compact-dual copy.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/rank/check_rank.py
python3 -B particles/rank/test_rank.py
```

The [replay log](../../verification/particle-rank/replay.txt) covers 30 new source modules with 68 theorems and 13 definitions. All 81 axiom reports are empty. The new modules were rebuilt with 243 matching prepared upstream modules. The kernel rejected a deliberately corrupted proof. The highest observed resident memory was 970,704 KiB. A final sample was unavailable at shutdown.

| Scope | Declarations | Theorems |
| --- | ---: | ---: |
| Public rank theorem | 3,646 | 3,021 |
| Combined general replay without host natural numbers or the field model | 3,708 | 3,075 |
| Full replay including the closed examples | 6,967 | 5,523 |

The general statements and their proofs use the recovered arithmetic. The closed example passes through `polar_closed`, whose construction uses Lean natural numbers. Both replays still rely on the Lean kernel and its rules.

The [checker](check_rank.py) compares the theorem inputs against the datum lock and preserves the previous proof inventory. The [tests](test_rank.py) independently check small integer calculations and test that altered premises and dependencies are rejected. They supply no proof data to Lean.

For a fresh replay using matching staged dependencies, run `python3 -B particles/rank/check_rank.py --prepared`. The `--replay` flag also rebuilds the local packages upstream of this one. Both use the shared single-worker guard and require the compiler and base proof data described in [the parent package](../README.md#verification-of-the-scaling-and-shell-results).
