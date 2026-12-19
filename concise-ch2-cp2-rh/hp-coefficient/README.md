# The first coefficient of the finite prime trace

[Public theorem](HVReturn.lean#L35) · [Premise audit](PREMISES.md) · [Hilbert–Pólya plan](../hilbert-polya/README.md)

**Every zero of the finite trace on a fixed prime order has a nonzero linear coefficient in the squared shift.** The arithmetic recursion determines this coefficient. The [previous measurement](../hp-variation/README.md) determines a change at the join. They give the same row.

Write $z=d^2$, $\tau$ for the trace, $v$ for the midpoint, and $t,V$ for the first coefficients of $\tau,v$ respectively. At a self-adjoint shift [the identity on the actual graph](HVReturnPair.lean#L118) is

$$
t\,v^* - V\,\tau^* = \langle\Phi,\Phi\rangle > 0 .
$$

Here $\Phi$ consists of the original input positions on the two traversals. At a zero, $t v^*$ alone gives the mass. This excludes both $t=0$ and $v=0$. At a blank midpoint the second term carries the entire mass.

## One order and two shifts

The [original walk](../prime-selection/RHProbeWalk.lean#L25) starts with the two unit inputs $(1,0)$ and $(0,1)$. At each step its paired readings give, in the recovered scalar coordinates,

$$
j=h+zu,\qquad y=nu+j ,
$$

where $n=pp^*$ comes from the prime at this step. [Both directions](HVProbe.lean#L18) identify the old walk with the projection of the new one. In particular every earlier walk admits the extra readings.

Now give the same order a second shift $s$. Start both changes at zero. From the old position $u$ and incoming changes $(U,H)$, the [second row](HVSequence.lean#L34) reads

$$
J=H+u+sU,\qquad Y=nU+J.
$$

The term $u$ is forced by multiplying the shift and the position. If $s=z+\delta$ and the second position is $u+\delta U$, then $s(u+\delta U)=zu+\delta(u+sU)$. This is the [single-step comparison](HVSecant.lean#L34). It works even when the gap is zero.

Use $(u,h),(v,g)$ for the final columns and $(U,H),(V,G)$ for their changes. The [two diagonal sums](HVArithmetic.lean#L37) are $\tau(z)=u+g$ and $D(z,s)=U+G$. They exist and are unique by rows at every pair of aligned shifts on the chosen order. The [exact comparison](HVArithmetic.lean#L76) gives

$$
\tau(s)=\tau(z)+(s-z)D(z,s).
$$

At unequal shifts this equality fixes $D$ by cancellation. At equal shifts the equality loses that information. The same step rule still fixes $t=D(z,z)$ uniquely. Indeed the first coefficient of $(z+\varepsilon)(u+\varepsilon U)$ is $u+zU$. This is precisely the [coincident rule](HVStep.lean#L34). The formal result concerns the linear coefficient propagated through the arithmetic steps. No limit or analytic differentiation rule enters the proof.

## Why both outputs return

[Construction from the sequence](HVCopy.lean#L46) gives a single graph before either shift is evaluated. The empty traversal has trace two and change zero. On each nonempty order the [original and driven trials](HVPort.lean#L36) exist together for every aligned incoming pair and its change. They share the same cell equations, positions and tests. The change of the output includes a contribution from changing the input to the second traversal.

The old area is the norm of the endpoint $q$. The [second area calculation](HVArea.lean#L29) gives

$$
ug-vh=qq^*,\qquad Ug-vH=Vh-uG.
$$

At a step, adding $u$ and $v$ to the respective incoming changed boundary readings subtracts the same $uv$ from both mixed areas. The original area theorem then multiplies both by $n$. No positivity or spectral condition is needed to equate them.

Starting with $(0,q)$ and a blank change, the first traversal reads $(v,g)$ and $(V,G)$ by rows. Subtracting the arithmetic trace and its coefficient leaves $(v,-u)$ and $(V,-U)$. The [second traversal](HVEnd.lean#L36) returns the old pair to $(0,-q^*)$. Its changed position cancels by commutativity. Its changed outgoing reading cancels by equality of the mixed areas. Thus **both** changed outputs vanish.

## What this proves about a zero

[The nonvanishing proof](HVRealize.lean#L79) starts with an aligned squared shift at which the arithmetic trace vanishes. It constructs both trials and uses the old mixed pairing to prove $z=z^*$. Testing the changed trial against the old one identifies the first coefficient with the unique jump selected by the position test. This proof needs neither an eigenpair nor a choice of square root for $z$.

When $d^2=z$, [every accepted original trial](HVLaw.lean#L59) on the specified realization gives the same change row. When also $d=ih$ for an aligned $h$, the [joint witness](HVFound.lean#L41) contains the arithmetic coefficient, both returns, the measured mass law and an eigenpair on that graph's own observed family. For $p=1+i$, $h^2=3$ and $z=-3$, the [closed example](HVReturn.lean#L87) gives $t=1$.

## Why the order still matters

[Independent coordinate controls](test_coordinates.py) use $a=1+i$, $b=2+i$, $c=3-2i$. Both words end at $11+23i$. Each table entry lists the trace and linear coefficient.

| Order | At $z=0$ | At $z=-7$ |
| --- | ---: | ---: |
| $a,b,c,b$ | $(651,814)$ | $(0,107)$ |
| $a,b,b,c$ | $(651,790)$ | $(168,83)$ |

Even when the two trace values agree, their coefficients can distinguish the orders. This is a coordinate diagnostic. The Lean uniqueness theorem fixes the whole order. Taking a union over endpoints would still retain [extra finite zeros](../zeta-axis/IDENTIFICATION.md#L72).

## Next comparison

The [joint witness](HVFound.lean#L41) places the returning trial and the eigenstate on one graph. It does not yet identify the trial with the first slot of that state. The next test is to [lift that very trial](../hp-transport/HTLift.lean#L75) and recover it in the [observed family](../hp-return/HNExact.lean#L41).

The [unit observation](../hp-midpoint/HMProbe.lean#L26) reads one slot. The [eigenstate](../hp-transport/HTEigen.lean#L26) has two. Write $m=\langle\Phi,\Phi\rangle$. If testing the slots separately forces equal masses, each signed state's weight should satisfy

$$
w_\pm=\frac{vv^*}{2m}=\frac{v}{2t},\qquad t(w_\pm+w_\pm)=v .
$$

The example $p=1+i$ predicts weight $1/2$ for each sign. A case with unequal slot masses at a nonzero eigenvalue would defeat this argument. Even with the formula, counting returns along odd powers as independent states would require a comparison across orders.

The [coordinate test](test_coordinates.py) measures both slots separately at 12 zeros and repeats each order one through nine times. The 60 odd repetitions reproduce the zero, with weight per sign divided by the number of repetitions. All 48 even repetitions miss it. This is evidence for a further comparison in Lean.

These finite results leave open a common Hilbert space and dense domain, full self-adjointness there, discreteness, and the independent identification of the spectrum with every nontrivial Riemann zero including multiplicities. In the signed normalization the target ordinate is $h/2$.

## Verification

**2026-12-19** · The [fresh replay](../verification/hp-coefficient/replay.txt) compiled 257 sources. All 63 local declarations reported no axioms. The independent general replay checked 3,165 theorems in 3,887 declarations without native natural numbers or the field model. With the closed example the empty kernel replayed 7,139 declarations and checked 5,606 theorem statements. It checked all three input domains against `polar_select` and rejected a corrupted proof of `hv_return`.

The [inventory](../verification/hp-coefficient/summary.json), 37 [audit tests](test_coefficient.py) and five [coordinate tests](test_coordinates.py) passed. The coordinate checks include 7,744 pairs of shifts on 121 orders, 968 with equal shifts, and 2,280 graph trials on the 120 nonempty orders. The trials include 12 zeros and 51 blank midpoints.

Run from the RH copy using the [prepared compiler and archive](../polarization/README.md#verification). The [checker](check_coefficient.py) uses the shared exclusive lock, a single Lean worker and 9,536 MiB allocation and resident memory limits. Peak child RSS was 1,017.8 MiB. Two source compiles lost an exit reading after an object write. Both outputs were discarded and the guard checked the replacements. The kernel audit ran once.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-coefficient/check_coefficient.py --build HVReturn.lean
python3 -B hp-coefficient/check_coefficient.py --replay
python3 -B hp-coefficient/check_coefficient.py --inventory
python3 -B hp-coefficient/test_coefficient.py
python3 -B hp-coefficient/test_coordinates.py
```
