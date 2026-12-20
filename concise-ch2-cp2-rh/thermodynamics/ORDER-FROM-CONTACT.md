# Which observation came first?

Two retained collections can be measured separately. Take the nearest contact of the second one. **If no row in the first collection answers that contact, the first collection is strictly smaller.** The converse holds too. This works even when the two observations are far apart, supplied in reverse order, or taken at the same stage.

The comparison needs no clock. It recovers the order of the collections obtained by [retaining all previous evaluations](README.md#repetition-and-exact-return). Whether physical states must follow that particular sequence is a separate question.

## A test with no named zero

Write $E_i,E_j$ for the collections at arbitrary positive recovered counts $i,j$. Denote their peaks by $x,y$ and their nearest contacts by $z,v$. The [contact test](ThermalRawPrecedence.lean#L45) and the [returned-label test](ThermalOrderComparison.lean#L25) give

$$
\begin{aligned}
i<j
&\quad\Longleftrightarrow\quad E_i\subsetneq E_j\\
&\quad\Longleftrightarrow\quad \neg\exists a\in E_i,\ Q(a,v)\\
&\quad\Longleftrightarrow\quad \neg\exists a\in E_i,\ \exists b,\ L(a,v,b)\land L(e,e,b).
\end{aligned}
$$

Here $L(a,v,b)$ says that the partner table returns the label $b$ at $(a,v)$. The last test compares output names against the unit diagonal. It can be used without assigning any label the number zero. A tie is simpler still. If $L(x,v,b)$ then

$$
i=j\quad\Longleftrightarrow\quad L(e,e,b).
$$

All equalities of points and counts mean agreement on the comparison rows. The label test is available after selection. The [alternative entry laws](RETURN-LABELS.md) recover the blank before selection, using only the original relation and its directions.

## Why an unanswered contact detects order

The two collections need no supplied continuation between them. If $i<j$, the [difference of their counts](ThermalRawPrecedence.lean#L23) reconstructs the intervening evaluations. Uniqueness of retention identifies the result with $E_j$ on every input. Its peak has larger squared radius.

For [any names of the two extrema](ThermalObservedExtrema.lean#L33) the peak and nearest contact multiply to the unit. Their squared radii do too. Hence $v$ has smaller squared radius than the least possible contact of $E_i$. A row of $E_i$ answering $v$ would contradict this minimum. On the other hand some row of $E_j$ does answer $v$. This witnesses strict inclusion. If the counts agree or are reversed, all rows of $E_j$ are already in $E_i$, including that witness.

## The two crossed cells

In scalar coordinates both matched cells return $(8,0)$. Exchange their second inputs. Write $a=xv=x/y$, so $yz=1/a$, and $B=a^3$. One and the same [factor](ThermalCrossScale.lean#L52) relates both pairs of readings.

$$
K(x,v)=B K(y,z),\qquad L(y,z)=-B L(x,v).
$$

Indeed $1+a=a(1+1/a)$ and $1-a=-a(1-1/a)$. Cube both identities and use the total reciprocal on the second one. The [zero case](ThermalCrossScale.lean#L23) is included. No division by a vanishing denominator is used.

For example the first two peaks are $1$ and $8$. Their contacts are $1$ and $1/8$.

| Input | Compact reading | Partner reading |
| --- | ---: | ---: |
| $(1,1)$ | $8$ | $0$ |
| $(8,1/8)$ | $8$ | $0$ |
| $(1,1/8)$ | $729/512$ | $512/343$ |
| $(8,1)$ | $729$ | $-1/343$ |

The compact readings differ by the factor $1/512$. The partner readings have opposite signs and the same factor in the other direction. The [crossing proof](ThermalCrossOrder.lean#L23) needs only positive peaks and the two inverse relations on the selected tables. It uses no series of observations.

## The same order in the four measured modes

A [single observation](ThermalObservation.lean#L24) records the collection, peak, nearest contact, coupled modes and the two direct endpoints. It contains no comparison with another collection. [Every positive count supplies one](ThermalObservation.lean#L33), and the proof [recovers an entropy interval](ThermalObservation.lean#L48) for any such reading.

Use the [four measured shells](COUPLED-ENTROPY.md) to write $I_i=[A_i+5/3,2A_i]$ for the direct interval, $N_i$ for the product of the four form diagonals, $T_i,S_i$ for the outer and contact ratios, and $U_i,V_i$ for the normalized and raw energy sums. Each line below is [equivalent to the same order](ThermalOrderReturn.lean#L26).

$$
\begin{aligned}
i<j
&\iff K(x,v)<K(y,z)\\
&\iff L(x,v)>0\\
&\iff \max I_i<\min I_j\\
&\iff N_i<N_j\\
&\iff T_i<T_j\\
&\iff S_j<S_i\\
&\iff U_i<U_j\\
&\iff V_i<V_j.
\end{aligned}
$$

For equal counts [the readings agree](ThermalObservationTie.lean#L24) even when all names differ. The [reverse implication](ThermalObservationOrder.lean#L24) uses this tie case as well as strict increase in the opposite order. Direct separation applies to the specified measured intervals. Arbitrary larger enclosures can overlap.

The [closed example](ThermalOrderModel.lean#L24) realizes two different counts on one solution. [Exact arithmetic checks](test_thermal.py#L1241) cover all ordered pairs among the first five peaks. The numerical test uses just the peaks for its contact search. The proof quantifies over the entire collection.

These tests distinguish every pair of distinct positive stages of retention. A repeated matched label therefore cannot certify a return of the whole collection. The argument does not identify a physical clock, a thermodynamic reset, or a unique physical interpretation of the measured ratios.
