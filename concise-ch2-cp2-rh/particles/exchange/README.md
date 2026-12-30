# Adjacent exchanges on measured compact sections

[The public theorem](ParticleExchangeReturn.lean) has the input of [polar_select](../../polarization/RHPolarSelection.lean). At every admitted unit it recovers both kernel faces and compares two calculations of a response. The first counts pairs of observed reports. The second uses the contraction of the measured metric from the [radial package](../response/README.md). [The closed model](ParticleExchangeModel.lean) realizes all the modes together on one carrier.

The earlier *Particles as Compact Dual Modes* asks about a finite operator on the four compact symbols. Here its coefficients, weights and spectral labels are all outputs. The proof does not assume a particle spectrum, a time evolution or an identification with physical particles.

## What the critical observation fixes

The [orders of compact sections](../ParticleModeReturn.lean) are $0,1,2,3$ up to row agreement. Write $P_j$ for the range of **count-valued** single projection reports at squared radius $j$. Its unique upper endpoint, excluded from the range, is $j+1$. This follows from [thermal_projection_count](../../thermodynamics/ThermalShellProjection.lean) and [particle_single_count](ParticleRates.lean). This counts different readings. An identification with the ranks of section spaces still needs a proof.

At each measured point take the four normalized diagonal readings

$$
(b_0,b_1,b_2,b_3)=(s^3,3qs^2,3q^2s,q^3),\qquad q+s=1.
$$

For each adjacent pair, compare quadrance times the earlier reading with spread times the next one. Count the latter once for each report of the earlier shell. [TransferTest](ParticleTransferTest.lean) asks for the **unknown** multipliers $m_j$ in the three equalities

$$
 m_j q b_j = |P_j|s b_{j+1}.
$$

The unit column at the unit input is critical by [particle_calibration](../response/ParticleCalibration.lean), which relates reversal to the graph test on both kernel faces. On that observation $q,b_0,b_1,b_2$ are all nonblank. Cancellation fixes the same triple of multipliers that works at every point, including the origin. The triple is $(3,2,1)$.

There is a second calculation of those factors. For $S=T+d$, the three changes of spread powers are

$$
 S^3-T^3=d(S^2+ST+T^2),\quad S^2-T^2=d(S+T),\quad S-T=d.
$$

[The polynomial identities](ParticleSecant.lean) hold without division. Evaluating **the factors** at $S=T=1$ gives exactly the same three rows. Equality of the input arguments alone would give three vanishing differences and could not identify the factors.

## Count the same pairs in both directions

[ReportRates](ParticleRates.lean) asks for three marking shells. The single count of each must pass the corresponding transfer test. On each edge fix the starting report and count all pairs of an opposite report with a marking report. Reverse direction using the same marking shell. [ReportRectangle](ParticleRectangle.lean) derives the unique count by indexing the pairs. Its proof checks coverage and detects agreement in both components.

| Adjacent orders | Mark count | Forward count | Backward count | Common total |
| --- | ---: | ---: | ---: | ---: |
| $0,1$ | 3 | 6 | 3 | 6 |
| $1,2$ | 2 | 6 | 4 | 12 |
| $2,3$ | 1 | 4 | 3 | 12 |

The last column is the directed count times the number of starting reports. [The balance proof](ParticleEdges.lean) gets the same total starting at either endpoint. Such balance alone leaves room to multiply both rates on an edge by a common scalar. The rectangular counts fix the scale.

[ExchangeAction](ParticleExchange.lean) takes arbitrary directed weights. At each order it sums the weighted differences from its immediate neighbors. The three observed counts in each direction give

$$
 Y=(6(I-J),\ 3(J-I)+6(J-N),\ 4(N-J)+4(N-W),\ 3(W-N)).
$$

The [inverse test](ParticleRateIdentification.lean) isolates the forward and backward rates at each boundary by using $(1,0,0,0)$, $(1,1,0,0)$ and $(1,1,1,0)$. Among all such adjacent difference actions, agreement on these three steps is equivalent to passing the report counts.

## Which form and which modes?

[ReportPairing](ParticlePairing.lean) weights the four terms of the conjugate pairing by the single report counts. [The full form](ParticleFullForm.lean) proves Hermitian symmetry of the pairing with the response. Its diagonal is

$$
 \langle v,Y(v)\rangle =
 6|I-J|^2+12|J-N|^2+12|N-W|^2.
$$

[Each squared norm](ParticleHermitian.lean) is a recovered scalar pairing. The sum is nonnegative and vanishes exactly when the four inputs agree. This is a finite statement on measured coefficients.

[The change of coordinates](../response/ParticleCoordinates.lean) represents $a+bq+cq^2+dq^3$ by

$$
 I=a,\quad J=a+b/3,\quad N=a+(2b+c)/3,\quad W=a+b+c+d.
$$

[Successive increments](ParticleIncrements.lean) are $x,x+y,x+2y+d$ where $3x=b$ and $3y=c$. [Adjacent cancellations](ParticleInterior.lean) then give [the same action](ParticleIntertwine.lean) as the formal flux of the contraction $q^2(1-q)$. In polynomial coordinates its result is

$$
 (-2b,\ 3(b-2c),\ 4(2c-3d),\ 15d).
$$

[The comparison for every input](ParticleAllReports.lean) includes the zero profile. [ExchangeMode](ParticleExchangeMode.lean) itself looks only at the exchange, one live observation, and agreement on one observation per attained order. The test contains no flux or label. [The spectrum](ParticleExchangeSpectrum.lean) is the same with and without unit normalization. The second coefficient distinguishes normalized modes. Each label determines the other measured coefficients up to row agreement.

| Response label | Normalized measured coefficients |
| ---: | --- |
| 0 | $(1,1,1,1)$ |
| 3 | $(1,1/2,0,-1/2)$ |
| 8 | $(1,-1/3,-5/9,1/3)$ |
| 15 | $(1,-3/2,1,-1/4)$ |

The table is an ordinary rational rendering of the recurrence checked by the [external exact arithmetic tests](test_exchange.py). Lean expresses the labels through the attained order $j$ and $j(j+2)$, and proves the profile characterization through the two equivalent response tests.

## What remains open

The report pairing and one-unit comparisons are questions posed to the solution. The exact matches show that the finite counting calculation recovers even the scale of the formal radial action. They do not prove that every physical dynamics must act by adjacent differences, that every possible comparison must count all destination and mark pairs once, or that single projection counts are section ranks. The three positive responses by themselves give no particle names, charges, spins or masses. The two routes share the recovered geometry and arithmetic. Only the rules of calculation are independent.

## Verification

Run from the separate compact-dual copy.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/exchange/check_exchange.py
python3 -B particles/exchange/test_exchange.py
```

The [replay record](../../verification/particle-exchange/replay.txt) covers 21 new modules, 57 theorems and 14 definitions. All 71 axiom checks are empty. The [checker](check_exchange.py) compares the actual binder domains to the original datum and checks that the previous declarations and theorem statements are unchanged. It checks the separation of the two calculations and the links used to compare them. The kernel rejected a deliberately corrupted existence proof.

| Checked closure | Declarations | Theorems |
| --- | ---: | ---: |
| Exchange theorem | 3,611 | 2,994 |
| Combined general replay without host natural numbers or the field example | 3,628 | 3,008 |
| Combined replay including closed models | 6,886 | 5,455 |

The public theorem inherits Lean's logic through the locked selection. The closed model still uses the earlier construction from host natural numbers. The proof does not reconstruct the host logic.

This run used `--prepared`. It reused 222 upstream modules with matching staged sources, rebuilt all exchange sources and replayed the combined proof closures from empty kernels. One worker ran under the 9,536 MiB guard. The highest available resident memory sample was 1,014,448 KiB. One sample was unavailable at the end of the secant check.

For an independent replay with matching staged dependencies, run `python3 -B particles/exchange/check_exchange.py --prepared`. To rebuild the upstream packages as well, use `--replay`. Both require the base proof data and compiler described in [the parent package](../README.md#verification-of-the-scaling-and-shell-results). The external arithmetic tests use Python fractions and supply no proof data to Lean.
