# Keeping both signed states on one relation

[Research list](../RESEARCH-TOPICS.md) · [Previous adjoint result](../hilbert-polya/README.md) · [Premise audit](PREMISES.md)

**The question.** The [graph comparison](../hilbert-polya/HPMixed.lean#L24) sees a squared displacement. Reversing a nonzero displacement keeps the same input and response, yet the two [whole-column outputs](../hilbert-polya/HPSigned.lean#L40) disagree. Can the same relation retain both readings without choosing a sign?

**The result.** [ht_return](HTReturn.lean#L31) constructs a common comparison for each finite graph. It equals its adjoint under the recovered pairing. The two signs of a nonzero mode give orthogonal states of that one relation. At zero the state still has a live input. The comparison also tells us exactly when one output can replace another.

This is a result about a relation on finite tables. Several outputs can have the same readings against every input in its domain. Hilbert–Pólya requires a particular operator and a proof of its complete spectrum. The choice of graph remains open.

## What supplies the construction

Start at [polar_select](../polarization/RHPolarSelection.lean#L46), with the input at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. Work at any recovered unit and retain the same two faces, pairing and finite sum. Write $[x,y]$ for the sum of the old point pairings. Its first argument is linear. The notation $a x$ means [keep the scalar beside the table](HTRead.lean#L27). There is no choice of one representative at every coordinate. All equalities of readings mean equality of rows.

A graph $R$ is a collection of the original input and response pairs $(x,r)$. Use two comparisons of whole columns.

1. A [reverse pair](HTAction.lean#L31) $(B,C)$ satisfies $[C,x]=[B,r]$ for every $(x,r)$ in $R$.
2. A [forward pair](HTAction.lean#L37) $(A,E)$ satisfies $[E,B]=[A,C]$ for every reverse pair. Conjugating the first test proves that [every original pair qualifies](HTAction.lean#L74).

The [paired relation](HTAction.lean#L44) takes $(A,B)$ to $(C,E)$ precisely when these two conditions hold. Its definition has no displacement, mode, trace or zero parameter. Keeping two slots and taking every compatible reverse pair are the comparisons under investigation. We have no theorem selecting this presentation among all possible observables.

### Why give the slots the same weight?

Keep both transports fixed. Give their crossed readings independent scalar weights $p,q$ and ask for

$$
p[C,A]=q[B,E]
$$

on every forward and reverse pair. [The exact alternative](HTBalance.lean#L35) is $p=q$ or every such crossing is blank. In the latter case any two weights pass. A [nonzero displacement with a graph witness](HTBalance.lean#L66) supplies a live crossing. Its value is $h[x,x]$, with $ih=d$ and $[x,x]$ live. This calculation uses the original comparisons before any paired eigenstate or sum of slots is used.

Thus within this family of reweightings the relative weight is forced whenever one crossing is live. A common factor remains free. Use the recovered unit on both slots. This neither classifies pairings with additional mixed terms nor selects the original graph.

## Adjoint and domain

The [paired reading](HTAction.lean#L53) adds the two slot readings. Write it as $\langle U,W\rangle$ and the relation as $T$. For valid presentations the [two-way theorem](HTSelf.lean#L48) proves

$$
 (U,V)\in T\quad\Longleftrightarrow\quad
 \forall (W,Y)\in T,\quad \langle V,W\rangle=\langle U,Y\rangle .
$$

Forward, the two crossed comparisons add to the equality. Backward, put a blank in one slot. Testing against each reverse pair recovers the forward condition. Testing against each original pair recovers the reverse condition. This proves the entire adjoint test, including which inputs pass.

For $(U,V)\in T$ and a valid $Z$, [the possible outputs](HTDomain.lean#L27) are exactly

$$
 (U,Z)\in T\quad\Longleftrightarrow\quad
 \forall W\in\operatorname{dom}T,\quad
 \langle Z,W\rangle=\langle V,W\rangle .
$$

The domain consists of inputs with at least one output. To prove uniqueness as seen by all valid tests, it now suffices to prove that domain readings separate the proposed outputs. One must check this for the actual graph. For example, the [coordinate control](test_transport.py) with an empty original graph has inputs $(0,b)$ and outputs $(c,0)$. Every such input misses a change of $c$.

## Returning to the original witness

A [signed state](HTEigen.lean#L26) has $(U,V)\in T$, live $\langle U,U\rangle$ and $\langle V,W\rangle=h\langle U,W\rangle$ for every valid $W$. The [reality proof](HTEigen.lean#L35) uses $W=U$ and the adjoint test. For states at $h,g$ the two orders of comparison give $h\langle U,W\rangle=g\langle U,W\rangle$. Hence [distinct signed readings force orthogonality](HTEigen.lean#L51), even when $h^2=g^2$.

Fix $(x,r)\in R$ with a live input and $h^2=-d^2$. The [original mixed reading](../hilbert-polya/HPMixed.lean#L35) says $[r,t]=h^2[x,y]$ for every $(y,t)\in R$. For $h$ live, take $k=1/h$. The reverse comparison now holds for $(kr,hx)$. At zero the diagonal equality forces $r$ blank on every tested coordinate and we can take $k=0$. In both cases [the resulting state](HTLift.lean#L75) is

$$
 U=(x,kr),\qquad V=(hx,r).
$$

Conversely let $U=(x,B)$ with any second slot and keep $V=(hx,r)$. Test against $(0,t)$. The [reverse implication](HTRecover.lean#L35) gives $[r,t]=h[B,t]=h^2[x,y]$ and recovers the original two-face graph test. The equivalence concerns this specified original member and form of output. An arbitrary eigenstate of the enlarged relation need not have that form.

Finally [apply the two adjoint laws](../hilbert-polya/HPAdjoint.lean#L76) to get $h$ and $-h$ for the same original witness. [Both lifts](HTSigns.lean#L27) have the same first slot. At nonzero displacement their opposite second slots cancel the first-slot overlap. The [closed example](HTReturn.lean#L111) uses the earlier two-place graph and exhibits a live zero state and the two orthogonal opposite states together.

## Why the domain matters on a repeated edge

Use the [whole-column discrepancy](../incidence-line/RHIncidenceColumns.lean#L66) already forced on a prime edge. For the repeated edge with blank outer values the input table is $(0,x)$ and the response table is $(x,-p^*x)$. Both are specified before choosing $d$.

**The obstruction holds for every recovered scalar $p$.** The [original test](HTEdge.lean#L34) excludes a zero mode. At zero the response would have to be blank, and its first entry is the join $x$. That would leave no live input. Yet the [same graph on the full paired tables](HTEdge.lean#L56) has a live zero state. Its two undetected directions explain the difference.

| Direction | Which comparisons miss it? | Consequence |
| --- | --- | --- |
| $b=(p,1)$ | Every response, since $[p,x]-[1,p^*x]=0$ | The state $U=(0,b)$ has a zero output $V$. |
| $a=(1,0)$ | Every input $(0,x)$ | The same $U$ admits $W=(a,0)$ as another output. |

The [general proof](HTMiss.lean#L28) gives $\langle W,W\rangle\ne0$ and $\langle V,W\rangle=0$. The outputs therefore differ on a valid test even though the entire domain misses the difference. The [small coordinate control](test_transport.py) illustrates this at $p=1+i$. The Lean proof constructs both tested places and realizes every $x$ independently of a spectral parameter. It uses the two edge discrepancies directly. It does not require a prime factor or assert the correspondence for a longer string.

## Next implication

Determine the observable directions from the two original families of readings. The [existing section span](../RHSectionSpan.lean#L26) suggests two tests of the same candidate. Generate combinations of the original inputs and, separately, of the original responses. Independently, ask which tables pair to zero with everything the respective family misses. Do these tests specify exactly the same directions, up to agreement of readings?

For the repeated edge the concrete prediction is that the second test recovers precisely $(0,x)$ and $(y,-p^*y)$ in the respective slots. Prove existence and uniqueness of the returned outputs there, then repeat the full adjoint test on that space. Check that genuine zero states survive and that the extra state above is excluded by the original comparisons. Compare both directions with [visibility at the join](../incidence-line/README.md#why-the-midpoint-matters) before extending to arbitrary strings. These steps remain open.

The [full target](../hilbert-polya/README.md#L43) still requires a selected space, completion, dense operator domain, discreteness and an independent arithmetic identification with orders of vanishing and no other spectrum. With $d=2s-1$, the target reading is $h/2$.

## Verification

**2026-12-19** · The guarded replay rebuilt 114 sources. All 48 local declarations reported no axioms. The general proof replayed 3,347 declarations and 2,775 theorems without native natural numbers or the field model. The full replay checked 6,602 declarations and 5,218 theorem statements, matched the original three binder domains and rejected a corrupted proof. The inventory and all 30 package tests passed.

Compared with [hp_return](../hilbert-polya/HPReturn.lean#L19), the only older lemmas newly reached by the public proof are [index_total](../RHIndexSum.lean#L45) and [index_axis](../RHIndexSum.lean#L55). They show a finite sum exists and lies on the recovered axis. The general proof inherits 82 host declarations, 14 project primitives and 13 additional recursors from selection. Eliminating that inherited logic remains open.

Run the checks in the RH copy. The replay needs the [prepared compiler and proof archive](../polarization/README.md#verification). The [checker](check_transport.py) waits for the shared guard and limits both allocation and resident memory to 9,536 MiB.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-transport/check_transport.py --build HTReturn.lean
python3 -B hp-transport/check_transport.py --replay
python3 -B hp-transport/check_transport.py --inventory
python3 -B hp-transport/test_transport.py
```

The [inventory](../verification/hp-transport/summary.json), [kernel ledger](../verification/hp-transport/kernel.json.gz) and [replay log](../verification/hp-transport/replay.txt) distinguish the general proof from its closed realization. The [negative controls](test_transport.py) change the inputs, dependencies and recorded claims in memory. The arithmetic in those small tests supplies no mathematical premise to Lean.
