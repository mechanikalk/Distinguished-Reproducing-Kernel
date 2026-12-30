# Which part of the triple depends on the frame?

[General theorem](ParticleRephaseReturn.lean#L33) · [Joint comparison](ParticleRephaseJoint.lean#L37) · [Closed example](ParticleRephaseModel.lean#L31)

The two tests select **one family up to opposite changes of phase**.
The actual quadratic graph can vary within that family. The squared
lengths $1/3$ and $2/3$ survive every such change. Exchange of the
original two probes can fail.

## The two tests

Use the [locked input](../../polarization/RHPolarSelection.lean#L46)
of one positive entry and the two local return equalities. At an admitted
unit $e$ take the [recovered pair](ParticleRephaseFrame.lean#L31) of
readings $A,B$ against $e$ and its perpendicular companion $f$.
Use either order of the critical phases $a,b$ with $a+b=ab=1$.
The motion $R$ has gains $a,b$ on $A,B$. For a quadratic $H$ write
$I(x)=H(Rx)$ and $J(x)=I(Rx)$. The [cyclic mean](../cyclic/README.md)
reads the mixed coefficient.

Consider **all quadratics of cyclic mean one**, hence
$H=iA^2+AB+kB^2$ where $i=H(e)$ and $k=H(f)$. Here $i$ is a
variable endpoint. As in the [area construction](../area/README.md),
$L_H$ is determined by $\Delta(L_H x,y)=H(x+y)-H(x)-H(y)$.
The [two questions](ParticleRephaseReturn.lean#L118) are

1. Does $L_H L_I$ equal $L_D$ for some quadratic $D$?
2. Does $L_{tH}$ preserve the compact kernel as a table action for
   some nonzero scalar $t$?

Neither the product nor the scale is specified. The test never asks
whether $A$ and $B$ can be interchanged. It appears inside the
conclusion of the general theorem. Its solutions are exhibited.

## The answer

The [equivalence](ParticleRephaseCompare.lean) gives exactly

$$
H=iA^2+AB-\bar i B^2,\qquad 2i\bar i=1.
$$

[Each allowed endpoint](ParticleRephaseGraph.lean) occurs and determines
one entire graph up to agreement at every input. Here is why both
comparisons matter.

* The two columns of $L_{tH}$ have coordinates $(t,-2ti)$ and
  $(2tk,-t)$. The [equal column lengths](ParticleRephaseLength.lean)
  imply [equal squared norms](ParticleRephaseBalance.lean) of $i,k$
  by cancellation. This argument works for an arbitrary mixed
  coefficient and uses no product test.
* [Equal norms](ParticleRephasePhase.lean) give a unit phase $m$ such
  that $mi=\bar m k$. When the two entries vanish the proof also
  works. The [motion](ParticleRephaseMotion.lean) with gains $u,\bar u$
  and $u^2=m$ preserves both kernel faces. Its
  [effect on the three terms](ParticleRephaseFit.lean) is to multiply
  them by $m,1,\bar m$ respectively.
* The motion [commutes with the cycle](ParticleRephaseCommute.lean)
  and [carries the product](ParticleRephaseProduct.lean). The resulting
  graph is [exchange symmetric](ParticleRephaseAlign.lean). The
  [previous closure theorem](../closure/README.md) now applies and
  forces the common endpoint $c$ to satisfy $2c^2=-1$ and
  $\bar c=-c$. [Undoing the change](ParticleRephaseEndpoints.lean)
  gives the displayed answer.
* Conversely, [either symmetric representative](ParticleRephasePresent.lean)
  can be moved to every graph in the answer, preserving the product
  test and recovering a scale that preserves both kernel faces.
  This proves sufficiency for all endpoints.

For example, [take the same critical phases](ParticleRephaseUnequal.lean)
and endpoints $ac,bc$. This graph passes and $ac\ne bc$. It fails
literal exchange in the given frame. Thus fixing the exchange picks
representatives within the family.

## What stays fixed

Write $h=a-b$. [Each of the three cyclic products](ParticleRephaseCycle.lean)
selects the same nonzero scale $s$ up to equality of rows. It satisfies
$sh=1$. For instance $L_{sH}L_{sI}=L_{sJ}$, applying the rightmost
map first. The [joint proof](ParticleRephaseJoint.lean) recovers the
[earlier thirds](../turns/README.md) using those very witnesses.
The diagonal entries of $L_{sH}$ are $s,-s$, with
$s^2=-1/3$ and $s\bar s=1/3$. The two off-diagonal entries each
have squared norm $2/3$. The resulting array of squared norms is

$$
\begin{pmatrix}1/3&2/3\\2/3&1/3\end{pmatrix}.
$$

The [two-image contribution](../thirds/README.md) gives the signed
values $-1/3$ on the square and $2/3$ on the mixed product. A squared
norm by itself does not record this sign.

## Particle interpretation and open questions

The [particle paper](../../../papers/particles-compact-dual/tex/main.tex)
suggested the question about a twofold and a threefold distinction.
The [six distinguishable graphs](../area/ParticleAreaFrame.lean#L33)
combine either linear reading with any of three quadratic directions
in a selected cycle on **two independently variable inputs**.
A turn mixes the two linear readings. Calling the six graphs six
individual particles would require a criterion that identifies states
across changes of frame.

There is an [additive reading](../composition/README.md) on represented
products. Measuring $A$ and $B$ against the same marked $A$ gives
$-1/3$ and $2/3$ respectively. The unique additive extension of those
readings has value $i-j/3$ at order $j$ and transverse index $i$.
This index is independent of the endpoint notation above. The two-image
contribution itself fails additivity. For example, the additive reading
of $A^2$ is $-2/3$ while the contribution on $A^2$ is $-1/3$.
Which observation would measure electric charge remains open, as does
any identification of a quark flavor or color.

The [earlier normalization](../tripod/ParticleTripodNormalize.lean)
concerns a different comparison involving exchange, perpendicularity
and displacement. Here mean one delimits the class being classified.
Can the product and kernel requirements force a live mean before
normalizing? Which comparisons on the two inputs are forced by exact
return? Both questions concern the choice of observation. Neither
adds a premise to the datum.

## Verification

The only direct Lean import from outside this folder is
[ParticleTurnsReturn](../turns/ParticleTurnsReturn.lean). All new
declarations are theorems. The general result retains the
[existing host logic](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md#lean-is-the-checker),
including predicates, equality and elimination. The closed example
inherits the field construction and host natural numbers through
`polar_closed`. Lean and its checking machinery remain dependencies.

From the separate copy run

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B particles/turns/check_turns.py
python3 -B particles/turns/test_turns.py
python3 -B particles/rephase/check_rephase.py
python3 -B particles/rephase/test_rephase.py
~~~

With matching prepared upstream modules use `--prepared` on the
[checker](check_rephase.py) for a fresh rebuild of this folder and
empty-kernel replay. Use `--replay` to rebuild the upstream particle
modules too. Run one guarded Lean worker at a time. The [tests](test_rephase.py)
use exact examples and deliberate changes to the saved proof inventory.
They supply no data to Lean.

### Recorded checks

The [fresh replay](../../verification/particle-rephase/replay.txt)
rebuilt 20 modules against 762 matching prepared upstream modules.
All 34 theorems reported empty axiom lists. The three input domains
matched `polar_select`. The general entries replayed 4,621 declarations
and 3,917 theorems without host natural numbers or the field model.
Including the closed examples, the empty kernel accepted 7,905
declarations and checked 6,390 full theorem statements. It rejected
the deliberately corrupted existence proof.

The [archive](../../verification/particle-rephase/summary.json)
matched the replay with 829 fingerprints. Five exact examples and
four audit tests passed. Upstream checks covered the datum lock and
seven tests, the thermal inventory and 134 tests, and the turns
inventory and eleven tests. The compared files matched the thermal
checkpoint `64f7a1f61` and the four input and critical-line files at
`4fe8bb34e`. The [full thermal replay](../../verification/particle-products/thermal-replay.txt)
is an earlier run. This replay covered the thermal dependencies used here.

One worker ran with allocation and resident limits of 9,536 MiB.
The highest available resident sample was 1,247,696 KiB. One final
reading returned zero after the independent kernel reports. Lean
exited successfully. The recorded maximum covers observed samples.
