# What moves one exact table into another?

[Public theorem](ParticleMixingReturn.lean#L33) · [Frame](ParticleMixingFrame.lean) · [Closed example](ParticleMixingModel.lean)

Fix an admitted unit. Use the same kernel motion on both inputs of a
table. Can a nonidentity motion fixing that unit take even one exact
table to another exact table in the same row?

Only the second row allows it. The motion is unique and applying it
twice restores the original table. It takes a member of one triple to
a **different triple**. Expressed in the original three coordinates,
the coefficients are exactly the [two previously measured values](../thirds/README.md)
$-1/3$ and $2/3$. The question specifies neither a period nor any
coefficients.

## The tables

The [locked input](../../polarization/RHPolarSelection.lean#L46) supplies
one positive entry and two local return equalities. The construction works
at every admitted unit $e$. Write $A,B$ for the linear readings against
$e$ and its perpendicular companion in the recovered frame. For either
ordering of the critical pair $a,b$ we have $a+b=ab=1$. Set
$Z=a-b$, $m=a^2$ and $n=b^2$. Then $m+n=-1$, $mn=1$ and $m^2=n$.

On quadratics the motion $R$ with gains $a,b$ gives a cycle
$H,I=H\circ R,J=I\circ R$. The [area and product tests](../mean/README.md)
ask whether the area map $L_H$ preserves the compact kernel and
$L_H L_I=L_J$. Call such a cycle exact. Its first graph has the form

$$
 H=iA^2+jAB+kB^2,\qquad jZ=1,\quad k=\bar i,\quad 2(3i\bar i)=1.
$$

Here $i=H(e)$ is an endpoint value. Every such $i$ occurs. The next
two endpoints are $mi,ni$. Exact cycles exist and each gives six
distinct tables

$$
\begin{array}{ccc}
 A(x)H(y)&A(x)I(y)&A(x)J(y)\\
 B(x)H(y)&B(x)I(y)&B(x)J(y).
\end{array}
$$

The [previous calculation](../shared/README.md) asked when the six
tables could be permuted. Here we allow linear combinations and
compare the **whole** output at every $x,y$. All scalar equalities
mean agreement of rows.

## Why these are coordinates

For any exact cycle the coefficients of $\alpha H+\beta I+\gamma J$
on $A^2,AB,B^2$ are

$$
 i(\alpha+m\beta+n\gamma),\qquad
 j(\alpha+\beta+\gamma),\qquad
 k(\alpha+n\beta+m\gamma).
$$

The [three parentheses](ParticleMixingColumn.lean) are values of
one auxiliary quadratic $\beta A^2+\alpha AB+\gamma B^2$ at the
existing probes where the monomials read $(m,1,n),(1,1,1),(n,1,m)$.
All three multipliers $i,j,k$ are nonzero. Divide by them and use
[interpolation](ParticleMixingBasis.lean) to recover a unique triple of
coefficients. This works for arbitrary quadratic graphs, including zero.

The [coupling tests](../coupling/README.md) single out precisely the
tables $A(x)D(y)+B(x)E(y)$ with quadratic $D,E$. Thus each exact cycle
gives [six unique coordinates](ParticleMixingSix.lean) for every table
passing those tests. Conversely every choice of coefficients gives a
table passing them. Six coordinates alone do not select six states.

## Which motions survive?

A motion $V$ carries one table to another in row $F$ if

$$
 F(x)H(y)=F(Vx)C(Vy)\qquad\text{for all } x,y.
$$

First let $H,C$ range over arbitrary quadratics. A compact kernel
motion preserves [both row spans](ParticleMixingDiagonal.lean) exactly
when $A(Vx)=uA(x)$ and $B(Vx)=vB(x)$ for two scalars of norm one.
[Every pair occurs](ParticleMixingCommute.lean) on both kernel faces.
These motions [commute](ParticleMixingCommute.lean). If each $H$ must
have the same target $C$ in both rows, precisely the scalar motions
$u=v$ remain.

Now fix $Ve=e$. The motion has gains $1,s$ in this frame.
Ask for one transport between exact graphs, allowing different cycles.
Every exact graph has the same nonzero mixed coefficient $j$.
If the first factor has gain $r$, the mixed coefficient on the right
becomes $rsj$. [Cancellation](ParticleMixingCapture.lean) forces $rs=1$.

* In row $A$, $r=1$ forces $s=1$.
* In row $B$, $r=s$ forces $s^2=1$.

Thus the only possible nonidentity motion is the
[reflection](ParticleMixingTurn.lean) $T$ with gains $(1,-1)$.
The [converse](ParticleMixingSelect.lean) uses the explicit mixture below.
The identity works in both rows. The reflection works in row $B$.

## Where the thirds reappear

The two complementary motions give summed gains $-1$ on a square
and $2$ on the mixed product. The thermal projection count on a
live quadratic is three. Write $\ell=-1/3$ and $p=2/3$ for the
corresponding contributions. The [probe equations](ParticleMixingThirds.lean)
give $\ell+2p=1$ and $\ell+(m+n)p=-1$. Hence

$$
 U=\ell H+pI+pJ=-iA^2+jAB-kB^2.
$$

The [opposite endpoint](ParticleMixingOpposite.lean) satisfies the
original exact tests and [has a different cube](ParticleMixingMeasured.lean).
Since $H(Ty)=-U(y)$, moving [both inputs](ParticleMixingPull.lean)
gives

$$
 B(Tx)H(Ty)=B(x)U(y),\qquad A(Tx)H(Ty)=-A(x)U(y).
$$

[Uniqueness](ParticleMixingCycle.lean) excludes all other coefficients.
Starting the cycle at each successive member gives the matrix on row
$B$ and its negative on row $A$,

$$
 M=\frac13\begin{pmatrix}
 -1&2&2\\
 2&-1&2\\
 2&2&-1
 \end{pmatrix}.
$$

There are two roles for the same numbers. The [additive reading](../composition/README.md)
on represented positions assigns $-1/3$ to $A$ and $2/3$ to $B$
when measured against $A$. These first-factor values stay the same
across the three columns in each row. A row of $M$
contains both numbers. Its entries specify how the columns combine.
They cannot simply be read as the individual charges of the columns.

The two mixed cubic products $A^2B$ and $AB^2$ have additive values
zero and one. Identifying the additive reading with a conserved physical
charge remains open. The unit, the row,
the simultaneous action and the exact tests specify the question.
The theorem supplies witnesses and an exhaustive answer within that
question. It leaves the choice of cycle open and gives no identification
of physical quarks, colors, masses or generations.

## Verification

Run from the root of this copy after the [shared checks](../shared/README.md#verification).

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/mixing/check_mixing.py
python3 -B particles/mixing/test_mixing.py
~~~

The [checker](check_mixing.py) compares the source fingerprints and
proof inventory. Use its `--prepared` option with the matching upstream
build for a fresh empty-kernel replay. `--replay` also rebuilds the
upstream particle modules. Use the shared guard with one worker and
9,536 MiB allocation and resident limits. The [exact tests](test_mixing.py)
exercise both orientations and supply no input to Lean. The general
theorem is proved before recording membership. The separate closed
example uses the inherited field model. Lean's kernel and inherited
logic remain in use.

### Recorded checks

The [fresh replay](../../verification/particle-mixing/replay.txt)
rebuilt 17 modules against 820 matching upstream modules. All 23 new
theorems reported empty axiom lists. The binder check matched the
three domains of `polar_select`. The general replay covered 4,699
declarations and 3,995 theorems without host natural numbers or the
field model. With the closed examples, the empty kernel accepted 7,986
declarations and checked 6,471 complete theorem statements. It rejected
a deliberately corrupted existence proof.

The [inventory](../../verification/particle-mixing/summary.json) passed
with 887 source fingerprints. Seven exact arithmetic tests and four
audit tests passed, including individual removal of 114 required
dependencies. The upstream datum lock and seven tests, thermal inventory
and 134 tests, and shared inventory and nine tests passed. Four input
and critical-line files matched `4fe8bb34e`. The 3,278 files compared
with the thermal checkpoint `64f7a1f61` matched. The replay covers
the thermal dependencies used here. The standalone
[thermal replay](../../verification/particle-products/thermal-replay.txt)
is from a previous run.

One Lean worker ran at a time. The highest resident sample during
replay was 1,194,928 KiB. The guard stopped one check on a zero
resident sample after its axiom report. The retry of
`ParticleMixingOpposite.lean` passed, so that report appears twice.
