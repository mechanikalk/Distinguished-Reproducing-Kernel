# What can the two inverse motions resolve?

[The return theorem](ParticleTraceReturn.lean#L33) starts from [the original three clauses](../../polarization/RHPolarSelection.lean#L46). [The closed example](ParticleTraceModel.lean#L30) supplies a realization. We find **four possible scalar responses** to the unordered pair of motions and a **unique decomposition** into those responses for every compact reading. A response can contain distinct, nonproportional states.

## Question and scope

The [earlier paper](../../../papers/particles-compact-dual/tex/main.tex#L191) asks when a motion on components acts on the corresponding whole. The [factor result](../factors/README.md) already supplies the following comparison. A pair of primitive readings $A,B$ resolves the pairing. Exactly two motions preserving $AB$ have a displacement which is also a motion. Call them $R,S$. They are inverses and satisfy $Rx+Sx=x$. Both preserve the two kernel tables. The two primitive gains $a,b$ are conjugate critical readings with $a+b=ab=1$. Their roles reverse under the other motion.

What do these motions do to **other** readings? Compare the two evaluations at each point by addition, the operation already present in the displacement equation. Write

$$
(TF)(x)=F(Rx)+F(Sx).
$$

[TraceGain](ParticleTraceRead.lean#L32) tests the equation $TF=pF$ throughout the graph. This use of “trace” refers to the sum over the two images. Exchanging them leaves the test unchanged. The datum supplies both motions of a given resolving product. We have yet to prove that a particular product or this test singles out physical particles.

## Deriving the responses before choosing examples

The [general theorem](ParticleTraceAll.lean#L33) applies to **every** pair of compact table actions satisfying $Rx+Sx=x$. No product, frame, line, order or phase is supplied to the section being tested. The [realization](ParticleTraceRealize.lean#L34) then constructs a pair for which all four values occur. We use ordinary arithmetic notation below for operations on the recovered rows.

1. [Inversion](../factors/ParticleFactorInverse.lean) and [the third step](../factors/ParticleFactorPeriod.lean) give $S=R^{-1}$ and $R^3=S^3=-I$. In particular $R^2x=-Sx$ and $S^2x=-Rx$.
2. [Group the already recovered scaling orders](ParticleTraceParity.lean#L32) into the even and odd parts. For either part $F$, let $d$ be its reversal sign, so $F(-x)=dF(x)$ and $d^2=1$.
3. [Take the signed sum](ParticleTraceAverage.lean#L39) $Y=dF+TF$. At $Rx$ its three terms are $dF(Rx),dF(Sx),F(x)$. Therefore $Y(Rx)=dY(x)$, and [likewise at $Sx$](ParticleTraceStep.lean#L58).
4. The first component $U$ satisfies $3dU=Y$. The proof constructs it inside the compact span, using the recovered inverse of three. Both motions give $dU$, hence $TU=2dU$. For the [remainder](ParticleTraceSplit.lean#L35) $V=F-U$, cancellation gives $TV=-dV$. This yields the two pairs $(2,-1)$ and $(-2,1)$.
5. [A second comparison](ParticleTraceCancel.lean#L34) determines $u,v$ from $u+v$ and $ku+lv$ for distinct $k,l$. Applying it at opposite points proves that the parity components of a section with a single gain [inherit that gain](ParticleTraceInherit.lean#L33). Applying it to adjacent readings and their sums shows that a [live component must have one of the two gains](ParticleTraceChoice.lean#L35) of its parity. The four rows are [pairwise distinct](ParticleTraceDistinct.lean#L31). A zero reading alone would carry no information about the gain.
6. Conversely, [the gain determines the sign](ParticleTraceSign.lean#L31). The other parity component has to vanish at every input. Therefore the first comparison at opposite points and the second at adjacent points [give uniqueness](ParticleTraceParts.lean#L70) even for proposed decompositions supplied without parity data. [TraceParts](ParticleTraceParts.lean#L33) records only membership in the compact span, the sum, and the four gain equations. Any component may vanish. Uniqueness means agreement of the full section graphs.

## What the same pair separates

All ten [order and axis witnesses](../lines/ParticleLineTen.lean#L34) read the unit at one common point. [Their exact responses](ParticleTraceLines.lean#L73) follow by multiplying the recovered gains before adding them. The table groups these witnesses. Each entry stands for an entire section.

| Total order | Gain $2$ | Gain $-1$ | Gain $-2$ | Gain $1$ |
| --- | --- | --- | --- | --- |
| 0 | $1$ | | | |
| 1 | | | | $A,B$ |
| 2 | $AB$ | $A^2,B^2$ | | |
| 3 | | | $A^3,B^3$ | $A^2B,AB^2$ |

**The two outer cubes expose a real ambiguity.** Even if we retain the motions separately, each one multiplies both cubes by $-1$. The two cubes have the same order. Yet [at the frame directions](ParticleTraceCubes.lean#L32) their ordered values are $(1,0)$ and $(0,1)$. Neither is a scalar multiple of the other. The earlier axis measurement separates them by weights zero and three in this frame. The [earlier shared swap](../orbits/ParticleOrbitSwap.lean) exchanges the cubes, so they represent one class if the frame can move.

The six occupied cells in this table reproduce the [six shared-motion classes](../orbits/README.md#the-six-classes) on these representatives. The rows alone correspond to the [four minimal invariant families](../sectors/README.md). The columns alone describe the four trace gains. These two partitions differ. A change of frame can also change the product that determines the two motions. The table by itself gives no rule making one cell an elementary excitation or requiring all excitations to be resolved lines.

**A mixture illustrates why retaining the whole section matters.** The [quadratic](ParticleTraceOblique.lean#L64) $P=A(A+B)$ lies in order two. It passes neither the resolved-line test nor a single-gain equation. Its two components are still readable, since

$$
P(x)+P(Rx)+P(Sx)=3A(x)B(x).
$$

[The extraction theorem](ParticleTraceExtract.lean#L32) proves both directions for the graph value of $AB$, even where it is zero. Subtraction recovers $A^2$. The same row $3$ also counts the positions of the order-two [thermal projection census](../../thermodynamics/ThermalProjectionCensus.lean) and equals the norm of the [critical phase difference](../factors/ParticleFactorGap.lean). Those comparisons share the unit and the actual phase pair. The splitting argument itself only needs the recovered operations and the two motions.

This result classifies the responses of an explicit internal comparison. It supplies no particle names, rest masses, spins or electric charges. Neither the number of gains nor the number of displayed witnesses counts fundamental particles. The [physical interpretation in the earlier paper](../../../papers/particles-compact-dual/tex/main.tex#L627) remains separate.

## Verification

After the [factor package](../factors/README.md#rechecking), run from this copy

~~~sh
python3 -B particles/traces/check_traces.py
python3 -B particles/traces/test_traces.py
~~~

[The checker](check_traces.py) compares saved statements, binder domains, source hashes and proof dependencies. It rejects importing the frame examples into the general decomposition and adding the desired properties to the measurement. With the [prepared compiler and base proof data](../README.md#verification-of-the-scaling-and-shell-results), use `--prepared` to compile the new sources against matching upstream modules and replay both closures in independent kernels. Use `--replay` to rebuild upstream particle modules as well. [The Python tests](test_traces.py) exercise exact examples and changes to the proof graph. They provide no Lean proof data.

The only direct import from outside this folder is the local factor return module. The general proof uses recovered arithmetic. The closed instance obtains the prior field model through `polar_closed`. It inherits host natural numbers there. Predicate quantification, inherited logic and the checker remain on the [foundational elimination list](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

### Verification record

The [guarded replay](../../verification/particle-traces/replay.txt) rebuilt 24 modules against 515 matching upstream modules. All 40 theorems and both definitions reported empty axiom lists. The three binder domains matched `polar_select`, the example has no open inputs, and the independent kernel rejected a deliberately corrupted existence proof. The [inventory](../../verification/particle-traces/summary.json) records the combined replay, including earlier packages.

| Scope | Declarations | Theorems |
| --- | ---: | ---: |
| Arbitrary complementary motions and compact sections | 1,151 | 918 |
| Public theorem | 3,783 | 3,150 |
| Closed example | 7,037 | 5,593 |
| Combined general proofs without host natural numbers or the field model | 4,239 | 3,554 |
| Empty-kernel replay including the closed examples | 7,511 | 6,015 |

All nine trace tests passed. The datum lock, seven lock tests, factor inventory and ten tests, and thermal inventory and 134 tests passed. The [earlier thermal replay](../../verification/particle-products/thermal-replay.txt) is separate. All 3,278 tracked files of the thermal checkpoint and all four checked critical-line files matched their baselines.

The guard admitted one worker at a time under 9,536 MiB. The largest observed resident size during the replay was 988,848 KiB. Three replay samples and one preliminary sample were unavailable. The recorded maximum covers the available samples.
