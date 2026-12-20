# What does one blank on a shell determine?

The [general theorem](ThermalSuccessorReturn.lean#L27) starts with the same three clauses as [selection](../polarization/RHPolarSelection.lean#L46). At any recovered unit, finding exactly one blank on a shell determines a number $q$ and a new diagonal label $d$. The new shell reading is fixed even if the observer keeps only that label and discards every old row.

$$
d=q^{-3},\qquad
q_{\mathrm{next}}=\frac{q^6}{1+q^6}.
$$

Here $q$ is the compact quadrance of a contact. The equations are ordinary notation for the recovered operations, with equality up to agreement of rows. The [Lean statement](ThermalSingleEquation.lean#L52) uses a cube, a square and a measured radial cell.

## Reading the largest row from the shell

For any collection $E$ of points, look on the shell of quadrance $q$ for points $z$ with $L(x,z)$ blank for some $x\in E$. Count distinguishable **points on the shell**, even if more than one input gives the same blank. A [single blank](ThermalBlankShell.lean#L29) means there is such a point and all such points agree as rows. The blank can be identified by [matching the partner label at the unit diagonal](RETURN-LABELS.md#what-the-selected-labels-say).

Write $t$ for the squared radius of this shell, so $q=t/(1+t)$. The [equivalence](ThermalSingleCriterion.lean#L43) is

$$
\begin{aligned}
&\text{There is a single blank on this shell}\\
&\quad\Longleftrightarrow
\text{there is an attained largest squared radius }m>0
\text{ in }E,\\
&\qquad\qquad\quad mt=1\text{ and all rows reaching }m\text{ agree.}
\end{aligned}
$$

The forward direction is where the geometry enters. A row $x$ of squared radius $m>0$ can have contact only at [squared radius at least $1/m$](ThermalContactFloor.lean#L50). Above that threshold a [perpendicular of the same length](ThermalFrameSplit.lean#L41) gives two distinct contacts. In coordinates these are $x/m+bv$ and $x/m-bv$, with $v$ perpendicular to $x$ and $m\lvert b\rvert^2=t-1/m$. The positive difference supplies the norm witness. At equality the contact is unique and is represented by $x/m$.

Consequently a single contact forces equality for the row producing it. A larger input would already have two contacts on this very shell. A second maximum would have the same inverse contact and therefore agree with the first row. This [recovers the maximum](ThermalSinglePeak.lean#L59) without assuming finiteness, a list of previous stages or scalar inputs. It also gives $q=1/(1+m)$.

## Which outputs suffice?

For comparison, form [the full collection](ThermalPairedCells.lean#L29) $W$ of the old rows, all their compact outputs and all outputs on matched partner rows. This specifies the collection being examined. No rule about which rows a physical state has to keep is imposed.

If $x$ attains the maximum then some matched $y$ has

$$
K(x,x)=L(y,y)=(1+m)^3=d.
$$

Its squared radius $d^2$ is strictly greater than $m$. The nearest contact is $1/d=q^3$, giving the stated formula. The [subset theorem](ThermalBlankSuccessor.lean#L24) proves three facts for **every** $V\subseteq W$.

* No blank of $V$ has quadrance below $q_{\mathrm{next}}$.
* There is exactly one blank at $q_{\mathrm{next}}$ if and only if $V$ contains a representative of $d$.
* In that case no other quadrance has a single blank for $V$.

In particular, the full collection and either diagonal cell taken alone give the same answer. Each diagonal cell contains no old row. The reading determines the new maximum and forces a fresh label. It cannot establish retention of the old collection.

## How far can the equation be reversed?

[Every $0<q<1$](ThermalSingleEquation.lean#L23) occurs on a collection consisting of one row, allowing all its names. For a proposed output $a$ of squared shell radius $b=a/(1-a)$, [a predecessor with a single blank exists](ThermalPredecessorTest.lean#L63) exactly when

$$
b=q^6\quad\text{for some recovered }0<q<1.
$$

Such a previous quadrance is [unique](ThermalPredecessorTest.lean#L36). This tests existence internally and never assumes sixth roots. The test concerns arbitrary collections. It does not assert that every such collection occurs in the sequence starting from the blank.

The initial blank row alone has no single blank. Its [first full evaluation](ThermalSingleFirst.lean#L24) gives $q=1/2$. Every output from a collection that already has a single blank satisfies $0<q_{\mathrm{next}}<\min(q,1/2)$. Thus the first reading cannot have a predecessor of this latter kind. A finite chain following this update can neither reach zero nor repeat a positive reading.

## Recognizing consecutive observations

Now restrict attention to the [observations of retention](ORDER-FROM-CONTACT.md). For positive recovered counts $i,j$, take the observations separately. Let $T$ be the outer ratio, $S$ the contact ratio, and $I$ the direct entropy interval. The [measured contact](ThermalObservationSingle.lean#L24) has quadrance $2S$ and squared radius $S/T$. Hence

$$
j=i+1\quad\Longleftrightarrow\quad S_j=(2S_i)^6 T_j .
$$

The [reverse implication](ThermalRatioAdjacent.lean#L23) works because a single blank [identifies the count](ThermalSingleAdjacent.lean#L25) among retained stages. There is an [independent interval test](ThermalEntropyAdjacent.lean#L33). The whole interval $I_i$ lies strictly below $I_j$ and no interval of another actual observation lies strictly between them. If a count was skipped, the proof constructs an intervening observation. Only intervals from this measured family are compared.

| Count | Peak label | Nearest contact | $q$ | $S$ | $T$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | $1$ | $1$ | $1/2$ | $1/4$ | $1/4$ |
| 2 | $8$ | $1/8$ | $1/65$ | $1/130$ | $32/65$ |

The [closed example](ThermalSuccessorModel.lean#L25) realizes both kinds of report, the ratio equation, separated intervals and both energy increases in one solution. [Exact rational checks](test_thermal.py#L1279) also exercise transverse contacts, tied maxima, discarded rows and skipped counts. The general theorem needs neither a temperature bound nor a clock as input. It leaves open what singles out a physical history and a physical interpretation of these ratios.
