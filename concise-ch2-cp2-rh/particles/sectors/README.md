# Which distinctions survive both kernel symmetries?

[The ten-coordinate result](../rank/README.md) leaves a choice of frame. For example, keeping just the first coordinate of a linear section makes sense in one frame. A simultaneous motion can change that direction. Which families survive **every** such motion, and which of those have no smaller live family?

[The public theorem](ParticleSectorReturn.lean) answers this question in the compact column span at every admitted unit of [the locked datum](../../polarization/RHPolarSelection.lean). There are exactly four minimal live invariant subspaces. They consist of the sections of orders $0,1,2,3$. Thus the individual linear, quadratic and cubic coordinates do not give further invariant subspaces inside their respective orders.

## Two independently stated tests

[SharedAtom](ParticleSector.lean) tests a family of sections by four conditions.

1. Its members are in the compact column span, and membership respects equivalence of full evaluation graphs.
2. The family is closed under section addition, scalar multiplication and transport by **every** relation preserving both kernel tables. A table action is total and onto and respects the presentation of names.
3. Some member has a value distinguishable from the blank row.
4. Every live family with the same closure properties contained in this one contains it in return.

[PowerSpace](ParticleSector.lean) instead asks how a section responds to scaling the input. In scalar notation the test is $F(sx)=s^j F(x)$ for every displacement. The definition uses no motion, frame, minimality or thermal report. A blank section can satisfy multiple scaling laws.

[The equivalence](ParticleAtoms.lean) proves that the first test holds exactly for the whole family of a single attainable order. Equality of families means that they contain the same graphs. A live section has just one order up to row agreement. Doubling the input and cancelling its nonblank output detects that order. [The enumeration](ParticleFourAtoms.lean) proves existence of all four families, all six distinctions and exhaustion.

## Why one live homogeneous section suffices

The key result is [particle_generate](ParticleGenerate.lean). Fix an arbitrary invariant family containing such a section. All operations below stay inside that family.

1. [Move a live value to the unit](ParticleSectorMotion.lean). The recovered norm factors any point as a scalar times the image of the unit by one joint motion. The scaling law transports nonvanishing back to that unit. There is no division by the length of the original point.
2. [Hold the first direction fixed](ParticleTransverseRead.lean). The unused phase of the second direction is realized by a joint symmetry. Apply the unit, its negative and the two quarter turns. Two rounds of [opposite samples](ParticleSectorPhases.lean) extract the constant coefficient of $F(1,s)$ in $s$. It is the live reading at the unit. This calculation works within the intersection of the original family and the given order.
3. [Compare with the unit column](ParticleAxisGenerate.lean). Its component of the same order has constant reading on $(1,s)$. The recovered inverse of the live value gives the required scale. The earlier chart uniqueness proof upgrades agreement on the slice to agreement on the entire plane, including points with first coordinate zero.
4. [Vary the label](ParticleSectorColumns.lean). A joint motion handles the direction. Conjugate scalar transport in the pairing handles the length, including zero. Thus the corresponding component of every compact column is in the family.
5. [Extend to the span](ParticleSectorSpan.lean). The selected ray coefficient commutes with scalar multiplication and addition. On a homogeneous target it is the whole target. This proves minimality even for subspaces presented by arbitrary predicates.

For a general live family, [whole-point phase changes](ParticleSectorSplit.lean) isolate all four components. At a nonblank value at least one component is live. This supplies an actual homogeneous member for the preceding argument. No diagonalization theorem or irreducibility assumption enters the test.

[Inclusion](ParticleSectorInclusion.lean) of invariant families with a nonempty target is equivalent to inclusion of the minimal families they contain. For each homogeneous component, [four slopes](ParticleSectorBlank.lean) either produce a live value or identify the graph with the blank section. This avoids assuming a decision procedure for membership in arbitrary families. A zero subspace and an empty predicate contain no live family, which explains the nonempty target condition.

## A second way to distinguish the same families

[SectorCensus](ParticleSectorCensus.lean) uses any live member with a scaling law to read the single and paired thermal projection counts. It names no exchange operator. The proof shows that each minimal family has such probes and they all give the same counts. The count-valued reports are exactly the available coefficient positions in the chart, with any scalar allowed in each available position.

| Scaling order | Free coefficients and single reports | Paired reports | Response label | Second reading at unit normalization |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 0 | $1$ |
| 1 | 2 | 4 | 3 | $1/2$ |
| 2 | 3 | 9 | 8 | $-1/3$ |
| 3 | 4 | 16 | 15 | $-3/2$ |

The [critical observation](../exchange/README.md) fixes the transfer factors and hence the measured exchange rates. [The comparison](ParticleSectorModes.lean) proves that a normalized exchange mode exists exactly when the successor of its label is the paired count of a minimal family. The counts satisfy $h=j+1$ and $c=h^2$. The final column is the scalar rendering of the first edge equation $6(1-J)=\ell$ checked in [the examples](test_sectors.py). Lean proves directly that two matched profiles have the same second reading exactly when their minimal families agree, and that their remaining readings then agree too. The normalization and count match are explicit in this comparison.

## Limits and dependencies

The question of what survives the joint action is motivated by *Particles as Compact Dual Modes*. Minimality of linear families of compact sections is the question tested here. The paper supplies no group, representation list, label or extra rule. The proof does not identify these four families with elementary particles, or equate a profile label with a mass, charge or spin. Even the nonzero constant family is live in the section sense, while its exchange response is zero. A further identification needs a constraint distinguishing physical preparations and observations using the same returned object.

The proof uses one upstream import, `ParticleRankReturn`. The remaining imports are within this package. `polar_select` supplies a solution at every admitted unit. Its criterion supplies the marked comparison, frames, arithmetic and both faces. The unit phases, inverse of the live value, label directions and thermal probes are all produced in the proof. The recording rule is applied only after the conclusion has been proved. [The closed example](ParticleSectorModel.lean) uses `polar_closed` and recovers the same datum. The field construction and host natural numbers enter through that example. The general proof uses the recovered arithmetic. The inherited Lean type theory, proposition rules and kernel remain trusted, as detailed in [the development guide](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

## Verification

Run from the separate compact-dual copy.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/sectors/check_sectors.py
python3 -B particles/sectors/test_sectors.py
```

The [empty-kernel replay](../../verification/particle-sectors/replay.txt) rebuilt 19 modules using 273 prepared upstream modules. All 32 theorems and six definitions have empty axiom reports. The three public binder domains agree with `polar_select`, and the kernel rejected a corrupted proof. The per-process guard was set to 9,536 MiB. The highest observed resident memory was 980,400 KiB. Two samples were unavailable as workers exited.

| Proof closure | Declarations | Theorems |
| --- | ---: | ---: |
| Public sector theorem | 3,681 | 3,048 |
| Combined general replay without host natural numbers or field construction | 3,756 | 3,114 |
| Full replay with closed examples | 7,016 | 5,563 |

The saved checks above passed along with the thermal and rank inventories and tests. The classification uses the chart theorem with its thermal support calculation. It is independent of the paired census and the response eigenvalues. The general proof has no dependency on the example or `DistinctAxis`.

[The checker](check_sectors.py) verifies the saved inventory, original binder domains, full dependency paths and earlier proof statements. [The tests](test_sectors.py) include altered assumptions, deleted proof steps and independent calculations. The example mixing matrix with entries $3/5,4/5$ serves only as a test. It has no role in the Lean argument.

Use `python3 -B particles/sectors/check_sectors.py --prepared` to rebuild the new modules and replay both proof closures with matching staged dependencies. Use `--replay` to rebuild the local upstream modules too. Both require the [compiler and base proofs](../README.md#verification-of-the-scaling-and-shell-results) and run through the shared single-worker guard.
