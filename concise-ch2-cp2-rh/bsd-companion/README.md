# What can the same trace miss?

The two slope-one chords in the [twist comparison](../bsd-twists/README.md) force exactly the same simple trace zero. Retain the slope and the **difference between the two ordinates**. These are measurements of the same chord. They lead to a precise question about which rational values can be recovered from two points.

The [public theorem](BZReturn.lean) uses the original three binder domains of [polar_select](../polarization/RHPolarSelection.lean#L46). The [result](BZReturn.lean#L26) keeps the two examples on the same graph, at the same unit and turn. For every realized order, the same reference gives the exchange for the second member and the two-point fit for the first. Yet the following rational test separates them.

| Reading | $Y^2=X^3+1$ | $Y^2=X^3+8$ |
| --- | --- | --- |
| Original slope-one pair | $(2,3),(0,1)$ | $(2,4),(1,3)$ |
| Squared slope and difference $(V,B)$ | $(1,2)$ | $(1,1)$ |
| Simple finite trace zero | $-3$ | $-3$ |
| Is there a rational point of the second cubic with $V=-2x^2$, $x\ne0$? | No | Yes, $(-2,8)$ |
| Is that extra point the reading of a rational chord? | | No |

This separates an entire class, including arbitrarily large denominators. The question uses ordinary coordinates here for legibility. In Lean rationality is [clearing to signed counts](../number-theory/CountField.lean) on the original rows. Equality throughout is agreement of rows.

## Recovering the second cubic

The [paper](https://zenodo.org/records/20807682) asks whether two measurements on the same object recover a common rank. The earlier [two-table comparison](../bsd/IDENTIFICATION.md) and the complexity question about forgetting a reading suggest first finding exactly what can be recovered. Retaining these two measurements and varying the anchor are choices of question. No group, rank formula or analytic object enters the input.

On $E_d\colon Y^2=X^3+d^3$, use the anchor $(-d,0)$ and a chord through it. [BZPair](BZPair.lean) asks for two points on that chord, with distinct abscissas, common slope $m$, squared slope $V=m^2$ and respective ordinates $U,W$ satisfying $W+B=U$. It assumes no sum or product of distances.

1. In the normalization of [BYChord](../bsd-twists/BYChord.lean) put $u=d/2$, $X=ux$, $r=x+2$ and similarly $t=y+2$. The original prime trace is $T(x)=3+(x-1)^2$. The [slope calculation](../bsd-twists/BYFit.lean) gives $rv=T(x)$ and $tv=T(y)$ with $uv=V$.
2. The [product](BZProduct.lean) follows from the two equal quotients at distinct rows. It is $rt=12$. At that product, [the trace equation](BZTrace.lean) is equivalent to $r+t=v+6$. [Restoring the scale](BZUnits.lean) gives the actual distances $R=ur$, $S=ut$ with
   $$
   R+S=V+3d,\qquad RS=3d^2,\qquad B=m(R-S).
   $$
3. [Taking the difference](BZDelta.lean) and squaring gives
   $$
   B^2=V\big((V+3d)^2-12d^2\big)=V(V^2+6dV-3d^2).
   $$
   [BZDual](BZDual.lean) tests this equation on rational rows without asking for points on the first curve or a rational square root.
4. Conversely, take any such $(V,B)$ with $V\ne0$ a rational square. Choose $m^2=V$. [Recover the distances](BZDual.lean) by halving $V+3d\pm B/m$. Their product forces both to be live. The [reverse proof](BZBack.lean) recovers both trace equations, constructs the two points and checks their ordinate difference. Equal distances would make twelve a rational square, [already excluded](../bsd-points/BPSquare.lean).

Thus [bz_image](BZBack.lean#L78) identifies the image **exactly** with the rational points of the second cubic whose first coordinate is a nonzero rational square. This is an equivalence of tests. The choice of square root is unnecessary for the test and need not be unique. [BZLaw](BZLaw.lean) also starts with just one point and its live chord and constructs the partner. [The family theorem](BZReturn.lean) supplies all the constants and covers every choice satisfying their equations for every positive count $d$.

## What lies beyond the image?

If $V=-r$ is negative, write $t=3d^2/r$. [The square gap](BZNegative.lean) gives
$$
(B/r)^2+r=6d+t.
$$
Write $r=a/b$ in lowest terms. Multiplying by $ab$ gives $H+a^2=6dab+3d^2b^2$ with $H=ab(B/r)^2$. The [common divisor calculation](BZCount.lean) reuses the earlier [cancellation proof](../bsd-four/BFCount.lean) to obtain $r=gx^2$ for a count divisor $g$ of $3d^2$ and a rational row $x$.

If also $r=py^2$ for a count prime $p$, then $pg$ itself is a rational square. [Divisibility of its count root](BZOdd.lean) forces $p$ to divide $g$. Consequently [every such prime](BZClasses.lean) divides three or $d$. In particular $V=-2x^2$ with $x\ne0$ requires even $d$, ruling out every such point at $d=1$. At $d=2$ the [witness](BZExtra.lean) gives $(-2,8)$ directly. The negative coordinate rules out any rational chord producing it.

Evenness alone would lose information. Multiplying $d$ by $a^2$ sends $(V,B)$ to $(a^2V,a^3B)$. [The scaling proof](BZScale.lean) and [its inverse](BZChange.lean) preserve every negative class for nonzero rational $a$. In particular the class of $-2$ is absent for every nonzero square parameter and present for every parameter twice a nonzero square. The even parameters four and two already give opposite answers.

## Where did the extra point come from?

There is a direct identification in ordinary coordinates. Look at the first curve at the reflection $X=d$ of its anchor $X=-d$. Look at the second curve at $V=-d$. At these two rows the equations read
$$
Y^2=2d^3,\qquad B^2=8d^3.
$$
Thus $(d,Y)$ on the original curve is equivalent to $(-d,2Y)$ on the second curve. The two maps double and halve the ordinate. At $d=2$ the generator $(2,4)$ itself gives $(-2,8)$. There is no contradiction with the failed chord lift. This comparison uses the reflected abscissa, whereas the chord measurement uses the squared slope.

For $d\ne0$, a rational point over $X=d$ exists exactly when $d=2x^2$ with $x$ rational. Indeed $x=Y/(2d)$ is the slope from the anchor. Conversely take $Y=2dx$. The [reflection proof](../bsd-reflect/BRLaw.lean) formalizes both directions and transfers the generation result to every such parameter. It concerns the specified abscissa. The absence of a single point would not exclude a whole square class. [The example at seven](../bsd-reflect/BRSeven.lean) excludes both this point and the whole class of $-2$, while a point at a different abscissa still escapes every finite list.

## Scope for BSD

The test distinguishes two families of representatives of two rational isomorphism classes. The missing values are rational points of the second equation. We do not infer that each missing point gives an independent direction. The [ordinary descent calculation](../bsd-twists/RANK.md) explains how the sizes of both sets of square classes enter the rank for these two examples. That relation to the full rational point group and the [global analytic argument](../bsd-twists/ORDER.md) remain outside Lean.

For an identification with classical BSD one must preserve independent rational directions and the multiplicity of the central zero on the same curve. The simple finite zero already agrees in the two examples while the extra class differs. Any rule that uses only that zero to decide presence of the class gives the same answer twice and is therefore excluded. This says nothing against an identification retaining more of the datum. A proof that the retained information suffices for arbitrary curves and orders remains open.

## Verification

[The checker](check_companion.py) pins the [twist inventory](../verification/bsd-twists/summary.json). It checks that the chord measurement does not consult the second cubic, that the second cubic does not require a square or a chord, and that the divisibility proof is independent of the exhibited point. The [closed model](BZModel.lean) uses the field tower only to instantiate the public theorem. The proof constructs the result before applying the recording rule.

~~~sh
python3 -B bsd-companion/check_companion.py --replay
python3 -B bsd-companion/check_companion.py --inventory
python3 -B bsd-companion/test_companion.py
~~~

All 17 new modules built separately. The 23 theorems and seven definitions reported no axioms. The [fresh replay](../verification/bsd-companion/replay.txt#L2791) compiled 606 modules, checked the three input domains against the original theorem and rejected a corrupted proof. The general proof uses 4,843 declarations including 3,914 theorems, without Lean natural numbers or the field model. The [inventory including the model](../verification/bsd-companion/summary.json) covers 8,095 declarations and 6,355 theorem statements. It records 82 inherited host declarations and 14 project primitives. They have not been eliminated.

An initial diagnostic caught a misplaced divisor in BZCount. The corrected step composes divisibility by the common divisor with divisibility by the cleared denominator. During fresh compilation the guard discarded and successfully retried RHPolarReturn, BSReading, BHUpper and BQBound.

The inventory comparison and all [12 tests](test_companion.py) passed. Seven use exact fractions, including a separate check of the reflected abscissa. Five check the saved proof and its rejection of altered inputs, conclusions, dependencies and inherited statements. All 346 preceding tests passed, including the common datum and thermodynamics checks. The [thermal replay](../thermodynamics/check_thermal.py) used the same driver with guarded source retries and matched its saved kernel byte for byte.
