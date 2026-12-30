# Three independent responses at each primitive weight

The [entry theorem](ParticleCyclicReturn.lean) starts from the [locked
datum](../../polarization/RHPolarSelection.lean#L46). The [closed
instance](ParticleCyclicModel.lean) supplies an example without premises.
All values are compared by row agreement, and sections by equivalence
of their entire graphs.

## The question

The [two-input calculation](../coupling/README.md) found three
independent quadratic coordinates at each of two first weights.
The [signed-area calculation](../alternating/README.md) recovered the
three scalar motions invisible to cubics. Each scalar motion acts by a
common multiplier on all quadratics. Can an already recovered motion
actually **cycle three independent readings** while leaving a first
weight fixed?

Let $A$ be the primitive reading against the unit and $B$ the one
against its perpendicular companion. Take the common input $w$ with
$A(w)=B(w)=1$. The mixed product $AB$ admits exactly two complementary
motions $R,S$. They are inverse to each other and their images add to
the original point. On the two primitive readings their gains are
$(a,b)$ and $(b,a)$ with $a+b=ab=1$. These are the critical phases
already linked to the internal line and its null comparison.

The theorem works for each admitted unit and both orderings of the
critical phases. It uses the recovered frame and the same two motions
for the measurements, scalar comparison and transport tests.

## Three probes and their inverse

Put $m=a^2$ and $n=b^2$. The earlier root identities give
$m+n=-1$, $mn=1$, $m^2=n$, $n^2=m$. The [three measured
rows](ParticleCyclicPoints.lean) follow from the motion of the two
primitive readings.

| Probe | $A^2$ | $AB$ | $B^2$ |
| --- | ---: | ---: | ---: |
| $w$ | $1$ | $1$ | $1$ |
| $Rw$ | $m$ | $1$ | $n$ |
| $Sw$ | $n$ | $1$ | $m$ |

For $H=iA^2+jAB+kB^2$, write $X,Y,Z$ for the three values of $H$
in that order. [Adding the rows](ParticleCyclicSum.lean) and
[adding their weighted versions](ParticleCyclicEdges.lean) gives

$$
3i=X+nY+mZ,\qquad 3j=X+Y+Z,\qquad 3k=X+mY+nZ.
$$

Thus the three values [determine the entire graph](ParticleCyclicRecover.lean).
The same recovered third that measured the quadratic census gives the
[first unit response](ParticleCyclicSeed.lean)

$$
U=(A^2+AB+B^2)/3.
$$

Its values are $(1,0,0)$. The other two responses $V,W$ are obtained
by [moving this section](ParticleCyclicRotate.lean). They give
$(0,1,0)$ and $(0,0,1)$. The three are pairwise nonproportional.
For every triple of recovered scalars, the unique section realizing it
is [the corresponding linear combination](ParticleCyclicSynthesis.lean)
$XU+YV+ZW$. In particular $U+V+W=AB$.

## How the cycle acts

The actions on points satisfy $R^2w=-Sw$. Quadratic readings are
[even](ParticleCyclicStep.lean), so the sign disappears on evaluation.
Transport has the exact orientation

$$
V(Rx)=U(x),\qquad W(Rx)=V(x),\qquad U(Rx)=W(x).
$$

For each of the two primitive first weights, [every accepted table
with that weight](ParticleCyclicFirst.lean) is reconstructed from the
three values $P(w,w),P(w,Rw),P(w,Sw)$. They can be set independently.
The [combined theorem](ParticleCyclicBasis.lean) moves the second
input of $A(x)U(y),A(x)V(y),A(x)W(y)$ cyclically, and likewise for
$B(x)$. The first argument stays fixed.

Under the [unit-probe product rule](../composition/README.md) the first
weights read $-1/3$ and $2/3$. This is a statement about the first
factor. None of $U,V,W$ alone [has an individual census
gain](ParticleCyclicFixed.lean). Each vanishes at a probe where the
two neighboring readings sum to one. Neither independent rotation
respects all coincidences of two-input tables on the diagonal. The
three-coordinate transport is established on the full table.

## Which scalar survives?

The mixed product spans the full fixed space for the measured cycle.
The dual question asks for a scalar assignment to arbitrary quadratics.
[CycleReading](ParticleCyclicChoose.lean) tests single-valued row
readings, scaling, addition, invariance under $R$, and normalization
to one on $AB$. No evaluation points or averaging formula occur in
this test.

The [mean](ParticleCyclicMean.lean) satisfies all these tests. To see
[why it is forced](ParticleCyclicNecessary.lean), add a section and its
two translates. All three probes now read $X+Y+Z$. Hence the sum is
$(X+Y+Z)AB$. Applying an invariant assignment to both presentations
gives three copies of its value on $H$ equal to $X+Y+Z$. Thus the
unique normalized reading on the quadratic space is

$$
\frac{H(w)+H(Rw)+H(Sw)}{3}=j.
$$

It [extracts the mixed coefficient](ParticleCyclicMixed.lean) and
assigns exactly one third to each unit response.

The [earlier manuscript](../../../papers/particles-compact-dual/tex/main.tex#L728)
also motivates asking what happens under **all** shared motions.
A [separate proof](ParticleCyclicScalar.lean) needs only uniqueness
of the output row, scaling and invariance. The scalar quarter-turn
on the whole plane sends a quadratic to its negative. Invariance and
scaling then force every assigned value to vanish. The full symmetry
condition is incompatible with normalization on $AB$.

## Scope

The cyclic basis is determined relative to the recovered frame and the
three unit tests. Reversing the order of the probes exchanges the two
translated responses. The quadratic space also contains arbitrary
mixtures. Three scalar cube roots, three independent coordinates and
three cyclically transported basis sections are different statements.

This gives an internal candidate for a threefold distinction shared by
both fractional first readings. The physical selection of these
two-input observables, color symmetry, electric charge, spin and a
particle interpretation remain open. In particular, the vanishing
of fully invariant scalar assignments does not prove confinement.

## Verification

After the [previous checks](../alternating/README.md#verification),
run the following from the separate copy.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/cyclic/check_cyclic.py
python3 -B particles/cyclic/test_cyclic.py
~~~

The [checker](check_cyclic.py) checks hashes, upstream proof records,
the original binder domains, required suppliers and exclusions. In
particular the inverse calculation is independent of the unit response,
and the obstruction for all shared motions is independent of the
three-probe reconstruction. The [tests](test_cyclic.py) include exact
arithmetic examples and mutations of the proof graph. The checker
accepts `--prepared` for a guarded rebuild against matching proof data
and empty-kernel replay, or `--replay` to rebuild the particle suppliers
as well.

The only import from outside this package is the local
[alternating entry](../alternating/ParticleAlternatingReturn.lean).
The general proof retains Lean's logic, types and quantification over
predicates. The closed example uses the existing field model and host
natural numbers through `polar_closed`. Elimination of the kernel and
its logic remains a [longer-term goal](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

The [recorded replay](../../verification/particle-cyclic/replay.txt) rebuilt
20 modules against 638 prepared upstream modules. All 33 theorems and
two definitions returned empty axiom lists. The three input domains
matched `polar_select` and the corrupted existence proof was rejected.
The independent kernel without host natural numbers or the field model
checked 4,437 declarations and 3,737 theorems. The combined kernel
including the examples replayed 7,715 declarations and checked 6,204
complete theorem statements. The [archive](../../verification/particle-cyclic/summary.json)
and all 11 tests passed. One worker ran under the 9,536 MiB guard, with
a highest observed resident sample of 1,136,528 KiB. Five samples were
unavailable during replay.

The original lock and seven tests, the saved thermodynamics inventory
and 134 tests, and the alternating inventory and 13 tests passed.
The 3,278 tracked files at thermodynamics commit `64f7a1f61` and the
four input and critical-line sources at `4fe8bb34e` matched byte for
byte. The [standalone thermal replay](../../verification/particle-products/thermal-replay.txt)
is an earlier record. The fresh replay here covers the transitive
closures needed for the present results.
