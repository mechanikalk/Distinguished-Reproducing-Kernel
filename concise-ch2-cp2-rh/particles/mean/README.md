# What fixes the scale of an exact triple?

[Public theorem](ParticleMeanReturn.lean#L33) · [Frame and suppliers](ParticleMeanFrame.lean) · [Closed example](ParticleMeanModel.lean)

We can drop the earlier restriction to quadratics with cyclic mean
one. The product and kernel tests together force a nonzero mean.
Requiring the product to give the next member exactly then fixes
the mean. The endpoints of this unscaled quadratic are conjugates.
Each has squared norm $1/6$.

## The question before choosing a scale

Start with the [positive entry and two local return equalities](../../polarization/RHPolarSelection.lean#L46).
At every admitted unit $e$ the [frame proof](ParticleMeanFrame.lean)
uses the same solution, two kernel faces and perpendicular companion
$f$ throughout. Write $A,B$ for the two linear readings against $e,f$.
Use either ordering of the [critical pair](../factors/README.md) $a,b$
with $a+b=ab=1$. Put $Z=a-b$. The critical comparison gives
$\bar Z=-Z$ and $Z\bar Z=3$.

The complementary motion $R$ has gains $a,b$ on $A,B$. Start with
**any** quadratic $H$. There are sections $I,J$ with
$I(x)=H(Rx)$, $J(x)=I(Rx)$ and $H(x)=J(Rx)$. This follows from the
[three readings](../cyclic/README.md), the [sum over a cycle](../tripod/ParticleTripodSum.lean)
and the existing motion on quadratic sections. In particular, the
cycle comparison has witnesses even for a blank or singular $H$.

The [area map](../area/ParticleAreaOutput.lean) $L_H$ is recovered from
$\Delta(L_H x,y)=H(x+y)-H(x)-H(y)$ for all $y$. Compare two questions
on this same cycle.

* [Weak comparison](ParticleMeanReturn.lean#L122). Is $L_H L_I$ the
  area map of *some* quadratic? Does $L_{tH}$ preserve the compact
  table for *some* scalar $t$?
* [Exact comparison](ParticleMeanReturn.lean#L129). Does $L_H$ preserve
  the compact table and does $L_H L_I=L_J$?

Products apply the rightmost map first. Neither question names an
endpoint, an exchange symmetry or a mean. The weak comparison leaves
the product and multiplier free. The exact comparison uses the
third graph already obtained from the same motion.

## Why zero mean is impossible

Write $H=iA^2+jAB+kB^2$. Here $i=H(e)$ and $k=H(f)$ are variable
endpoint values. The [cyclic mean](../cyclic/ParticleCyclicMean.lean)
is $j$. Put $U=L_H$, $V=L_I$.

1. If $j=0$, [the columns](ParticleMeanColumns.lean) obey
   $Ve=a^2 Ue$ and $Vf=b^2 Uf$. The calculation uses both area
   probes and works even when an endpoint vanishes.
2. If $UV$ is the area map of a quadratic, its polarized pairing
   is symmetric. Applying this to $e,f$, and using symmetry for $U$,
   gives [the cross equality](ParticleMeanCross.lean)
   $\Delta(Ve,Uf)=\Delta(Vf,Ue)$. Together with step 1 this gives
   $(a^2+b^2)\Delta(Ue,Uf)=0$. Since $a^2+b^2=-1$, the original
   two outputs span zero area.
3. Independently, [a compact action](ParticleMeanDet.lean) carries
   the unit area to a determinant of norm one. No multiple of a
   collapsed pair can do this. So [the joint tests exclude zero
   mean](ParticleMeanLive.lean). Even the scale witnessing an action
   [must be nonzero](ParticleMeanAction.lean) by evaluating at $e$.

Neither comparison alone suffices. For $H=A^2$ the product vanishes
and a column is zero. For $H=(A^2+B^2)/2$ the map preserves the
pairing but the product with its neighbor fails the area test.
[Exact tests](test_mean.py) cover these and other cases. They supply
no proof data.

## Two different multipliers

For every solution of the weak comparison, the [only multiplier
giving mean one](ParticleMeanNormalize.lean) is $v$ with $vj=1$.
Under rescaling by $v$ the product picks up two factors of $v$.
The [product proof](ParticleMeanProduct.lean) carries its witness
through this change and recovers a representing quadratic from an
exact scaled product in the reverse direction.

The [unit-mean classification](../rephase/README.md) applies to
$vH$. If $sZ=1$, all three exact products on the original graphs
require the same nonzero multiplier $u$ given by

$$
u=sv,\qquad uj=s,\qquad (uj)Z=1.
$$

The [transport theorem](ParticleMeanTurn.lean) proves the equality
of the full output graphs. The two diagonal squared norms are
$1/3$ and the off-diagonal squared norms are $2/3$, as before.
A zero multiplier alone would give a vacuous product, so the
product uniqueness statement ranges over nonzero multipliers.
The kernel comparison already excludes zero.

The [equivalence](ParticleMeanCompare.lean) goes both ways. A graph
passes the weak comparison exactly when some multiple gives the exact
comparison. Requiring the original graphs to compose sets $u=1$.
Consequently $jZ=1$. The unit-mean representative is then precisely
$ZH$.

## The equation and its full set of solutions

For every cycle, [the exact comparison is equivalent to](ParticleMeanEquation.lean)

$$
\boxed{H=iA^2+Z^{-1}AB+\bar i B^2,\qquad 2(3\,i\bar i)=1.}
$$

Indeed the endpoints of $ZH$ are $Zi,Zk$. Normalized solutions have
$Zk=-\overline{Zi}$ and $2|Zi|^2=1$. [The skew sign of the gap](ParticleMeanSixth.lean)
gives $k=\bar i$. Its norm gives $2(3\,i\bar i)=1$. Both
implications are proved with the recovered sums and products.
Names of scalars are compared by row agreement.

[Every such $i$ occurs](ParticleMeanGraph.lean). The construction
realizes the three coefficients, takes the two successive images
and applies the converse. At fixed $i$ the three full graphs are
unique up to agreement on every input. A [separate witness](ParticleMeanWitness.lean)
has unequal endpoints. The [remaining two product orders](ParticleMeanRotate.lean)
hold automatically, and all three maps preserve both kernel faces.

## What the six readings distinguish

The three values at $e$ advance by the factor $m=a^2$. They are
$i,mi,m^2 i$. They are nonzero and pairwise distinct. In the
[step proof](ParticleMeanStep.lean) a common input at which
$A=B=1$ recovers each quadratic from either two-input table.
At $e$ the two linear readings take the values $1,0$, separating
the two choices of first factor. Thus [every exact cycle](ParticleMeanSix.lean)
gives six distinguishable tables

$$
A(x)H(y),\ A(x)I(y),\ A(x)J(y),\quad
B(x)H(y),\ B(x)I(y),\ B(x)J(y).
$$

The [earlier particle paper](../../../papers/particles-compact-dual/tex/main.tex)
motivated looking at these distinctions. Its representation labels and
charge prescription do not enter this calculation. The
[values $-1/3$ and $2/3$](../composition/README.md) are the two first
readings measured against the marked reference. The six tables use
independent inputs. Restricting them to the diagonal changes the
question.

The freedom left is visible in the equation. Fixing the critical
orientation determines the mixed coefficient. Every endpoint with
the stated norm occurs. No absolute phase has been selected, and
the theorem counts six tables **within one cycle**. It gives no
global count of particle species. The first open identification is
which comparisons of the two inputs define the same physical state.
In particular one must show how the first readings transform when the
second input moves, and whether their signed values are conserved
as charge. Flavor, color and measured charge remain external comparisons.

## Verification and inherited dependencies

Only [ParticleRephaseReturn](../rephase/ParticleRephaseReturn.lean)
is imported from outside this folder. The new declarations are
theorems. The tests are local expressions in their conclusions.
The public proof applies the recording rule after deriving the
result. It retains the [host logic](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md#lean-is-the-checker)
of the locked selection theorem, including quantification, connectives,
elimination and equality. The closed example additionally uses
the field construction and host natural numbers through `polar_closed`.
The compiler, kernel and proof loader remain dependencies.

Run the following commands from the separate copy.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B particles/rephase/check_rephase.py
python3 -B particles/rephase/test_rephase.py
python3 -B particles/mean/check_mean.py
python3 -B particles/mean/test_mean.py
~~~

Use `--prepared` with the [mean checker](check_mean.py) for a fresh
rebuild of this folder and empty-kernel replay against matching
prepared suppliers. Use `--replay` to rebuild the particle suppliers.
The base archive and prepared local compiler are required. Use
one guarded Lean worker at a time.

### Recorded checks

The [fresh replay](../../verification/particle-mean/replay.txt) rebuilt
23 new modules against 782 matching prepared upstream modules.
All 37 distinct theorems reported empty axiom lists. The three binder
domains matched `polar_select`. The independent general replay checked
4,657 declarations including 3,953 theorems without host natural
numbers or the field model. Including the closed examples the empty
kernel accepted 7,942 declarations and checked 6,427 entire theorem
statements. A deliberately corrupted existence proof was rejected.

The [archive](../../verification/particle-mean/summary.json) and its
853 fingerprints matched the replay. The seven exact arithmetic tests
and four audit tests passed. The latter change the inputs, inject a
host dependency, remove suppliers and inject conclusions. The upstream
checks passed for the datum lock and seven tests, the thermal inventory
and 134 tests, and the preceding classification and nine tests.
The four compared input and critical-line files matched `4fe8bb34e`.
All 3,278 thermal checkpoint files matched `64f7a1f61`.
The [standalone thermal replay](../../verification/particle-products/thermal-replay.txt)
is an earlier run. This run replayed the thermal dependencies used here.

One worker ran with allocation and resident limits of 9,536 MiB.
The highest observed resident sample was 1,260,384 KiB. Two readings
returned zero after axiom reports. The order check exited successfully.
The guard stopped the step check and its retry passed, so its axiom
report occurs twice.
