# Where do the thirds come from?

The [general theorem](ParticleThirdReturn.lean) uses the [locked return
input](../../polarization/RHPolarSelection.lean#L46) and holds at every
admitted unit. The [closed model](ParticleThirdModel.lean) exhibits the
same conclusion. The two numbers occur as contributions to a return
average. Their physical identification as electric charges remains open.

## A calculation at one input

Take the two linear readings $A,B$ that together reproduce the pairing.
The [frame construction](ParticleThirdFrame.lean) recovers them along with
one input where $A^2,AB,B^2$ all read one. For the two complementary
motions $R,S$, the gains on $A,B$ are $a,b$ in one direction and $b,a$
in the other, with $a+b=ab=1$.

Keep the two images of **the same input**. Write $TF(x)=F(Rx)+F(Sx)$.
The mixed product is preserved by each motion. For either square the
two multipliers sum to $a^2+b^2=(a+b)^2-2ab=-1$. This gives the middle
column below before specifying any scale.

| Reading $F$ | Gain of $TF$ | Contribution of $TF$ to the average | Gain of $(F+TF)/3$ |
|---|---:|---:|---:|
| $A^2$ | $-1$ | $-1/3$ | $0$ |
| $AB$ | $2$ | $2/3$ | $1$ |
| $B^2$ | $-1$ | $-1/3$ | $0$ |

The full average retains the fixed part. The two fractions concern the
contribution from the other two images alone. Counting one fixed product
and two squares explains why their sum vanishes.

## Why this scale?

* On a quadratic the [existing return average](../traces/ParticleTraceAverage.lean)
  includes the original input and both images. [The pointwise equation](ParticleThirdScale.lean)
  checks the split at each input, including zeros.
* [CensusGain](ParticleThirdCensus.lean) asks which scalar, multiplied by
  the single projection count of the section's own order, gives its
  two-image gain. The measurement contains no prescribed fractions,
  order or count. The [thermal census](../../thermodynamics/ThermalProjectionCensus.lean)
  gives three single reports for a live quadratic. The count agrees with
  the squared norm of the difference of the [two critical phases](../factors/ParticleFactorGap.lean)
  that also gives a null graph.
* Leave the common divisor $m$ unknown. If $mx=2$, $my=-1$ and
  $x-y=1$, then [the scale is uniquely determined](ParticleThirdScale.lean).
  It must be $m=3$. The measured values already satisfy the unit
  difference. [Independently](ParticleThirdBalance.lean), the two
  equations $x-y=1$ and $x+2y=0$ hold exactly for the same two rows.
  These equations are consequences of the constructed readings. Neither
  is added to the return datum.
* [A second reading of the negative value](ParticleThirdExchange.lean)
  uses the normalized [exchange spectrum](../exchange/README.md).
  The order-two label is $2(2+2)=8$. The first radial equation gives
  $2(-b)=8$, and the coordinate rule gives $J=1+b/3=-1/3$.
  Among normalized exchange modes this value of $J$ selects that
  label in both directions. Its proof uses no two-motion trace.

## Scope of the selection

The [joint classification](../joint/README.md) characterizes the
quadratic line through the existence of a varying fixed reading. That
makes order two a distinguished place to test this comparison.
[For every complementary pair](ParticleThirdAll.lean), $-1/3$ occurs on
a live quadratic. The value $2/3$ occurs exactly when a nonconstant
section is fixed. Both occur together in the constructed frame. A scalar
pair realizes only the negative value on live quadratics. A mixture may
fail to have a single scalar response. All uniqueness statements use
agreement of relational rows.

The [earlier charge calculation](../../../papers/particles-compact-dual/tex/main.tex#L666)
asks about a chosen texture and a sign. No texture, charge formula or
list of particles enters the proofs here. The open step is to show why a
physical charge measurement would be this particular contribution. For
example, a proposed additive charge law on products would need its own
proof. The response of a product under a motion multiplies the individual
gains, and the sum over two motions need not be additive on products.
The occurrence of the fractions alone gives no such law.

## Verification

After the [joint checks](../joint/README.md#verification), run from the
root of this copy

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/thirds/check_thirds.py
python3 -B particles/thirds/test_thirds.py
~~~

The [checker](check_thirds.py) compares the source hashes and the
declaration inventory with the locked proof, tests the binder domains and
checks the dependency paths of the two calculations. The [tests](test_thirds.py)
include exact arithmetic and deliberate mutations of those paths. For an
empty-kernel replay use `--prepared` with the verified upstream proof data
or `--replay` to rebuild upstream particle modules. Each uses the shared
single-worker guard. The only direct import outside this folder is the
local joint return module. The general proof retains inherited logic.
The model uses host natural numbers only through the existing field
construction at `polar_closed`. These and the checker remain on the
[elimination list](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

The [saved replay](../../verification/particle-thirds/replay.txt) rebuilt
eight modules against 570 prepared upstream modules. All ten new theorems
and the measurement definition reported empty axiom lists. The combined
inventory contains 7,569 declarations including 6,069 theorems. The
independent general replay without host natural numbers or the field
model covered 4,295 declarations including 3,606 theorems. The binder
domains matched `polar_select` and the kernel rejected a corrupted proof.
All eight regression tests passed, including rejection of an extra
premise. Under the single-worker 9,536 MiB limit the highest resident
sample was 1,104,192 KiB. Two samples were unavailable.
