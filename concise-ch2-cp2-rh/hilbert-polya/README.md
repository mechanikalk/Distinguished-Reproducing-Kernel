# Two adjoint laws for a single observation

[Running research list](../RESEARCH-TOPICS.md) · **Paused · Hilbert–Pólya** · Started 2026-12-18

The [internal RH theorem](../incidence-line/RHIncidenceLine.lean#L61) establishes $s+s^*=1$ for a nonzero null observation. The [return theorem](../incidence-line/RHIncidenceReturn.lean#L67) identifies which stationary observations recover the finite prime trace zeros. This package asks a further question about the very same witness. **Which readings still distinguish the two signs of the displacement?**

## What the two faces force

Both [faces obey Hermitian reversal](../adjoint-kernel/README.md). The [two adjoint laws](../joint-reflection/RHJointParts.lean#L53) concern the operations read on the recovered plane. Use its pairing, its unit and any of its quarter-turns $i$. Equality of points below means agreement of comparison rows.

[HPMode](HPMixed.lean#L24) simply keeps the witnesses of [GraphNull](../incidence-line/RHGraphPair.lean#L63) in view. By [definition](HPMixed.lean#L30), taking their existence gives exactly the old test. A witness $(x,r)$ has a live input and pairs to zero against every $(y,t)$ in one relation. The graph test compares $(r,dx)$ with $(t,d^*y)$ through both faces. It can use any finite index sum. There is no assumed linear map.

1. **Test the witness against itself.** The existing [diagonal comparison](../incidence-line/RHGraphPair.lean#L71) and [skewness theorem](../incidence-line/RHGraphLine.lean#L40) give $d^*=-d$. Here $d=2s-1$ in the centered application. [The same argument](HPAdjoint.lean#L24) also gives $(d^2)^*=d^2$.
2. **Undo the turn.** [The turn law](../RHNorm.lean#L43) gives $i^*=-i$ and $ii^*=1$. Thus $ih=d$ has [one solution by row](HPAdjoint.lean#L55), namely $h=i^*d$. Conjugation changes both factors' signs, so $h^*=h$. The [two pairing laws](HPAdjoint.lean#L76) hold on the entire recovered plane. Multiplication by $d$ is skew-adjoint and multiplication by $h$ is self-adjoint. Also $h^2=-d^2$.
3. **Reverse the displacement, retaining the witness.** Since $(d^*)^2=d^2$, [each graph test still passes](HPAdjoint.lean#L39) for the same $(x,r)$. For the same turn $i$, undoing it on $d^*$ now gives $g=-h$.
4. **Compare a whole column.** At a live input $x_j$, [column reproduction](../incidence-line/RHIncidenceColumns.lean#L32) determines the rows $u=h x_j$ and $v=g x_j$. [Pairing each proposed output with that input](HPSigned.lean#L25) allows cancellation of its nonzero squared length, even off the scalar axis. Consequently

$$
 u\sim v\quad\Longleftrightarrow\quad h\sim g
 \quad\Longleftrightarrow\quad d\sim 0 .
$$

The graph test loses the sign. An oriented whole column still distinguishes it, as [the signed comparison](HPSigned.lean#L40) shows. This matters for a single-valued action. One cannot assign **both** signed values to the very same live input at nonzero displacement. The two orientations would need to be distinguished by the recovered structure. The result does not select an absolute orientation.

## What two different observations force

Keep the two faces, unit, finite sum and relation fixed. Let $(x,r)$ and $(y,t)$ be modes at squared shifts $z$ and $w$. Write $m$ for the sum of the input pairings and $A$ for the sum of the response pairings. [Split the first mixed reading](HPMixed.lean#L35) and [conjugate the reverse one](HPMixed.lean#L68). Reality of the second square gives

$$
 A+zm=0,\qquad A+wm=0 .
$$

[The mixed comparison](HPCompare.lean#L27) supplies one product row for $zm$ and $wm$. At distinct squared shifts every representative of **each** pairing total is blank. The proof covers zero shift and arbitrary relations, including ones with no prescribed action. Opposite shifts have the same square and do not qualify for this orthogonality conclusion.

## Witness and proof boundary

The [premise audit](PREMISES.md) traces each helper and the conditions inside the conclusion.

The [public theorem](HPReturn.lean#L19) starts from [polar_select](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. It uses the unchanged [directions](../Directions.lean) and [views](../profiles/RHViews.lean), one positive entry and both returns. Selection supplies the two faces and their pairing at every recovered unit. All adjoint and comparison claims use those same faces. The theorem constructs a turn and works for every turn. The result is proved before it is recorded.

[The example](HPExample.lean#L18) uses just two tested places. The first input is $(1,0)$ with blank response. The second is $(0,1)$ with response $(0,1)$. They belong to one relation at displacements $0$ and $i$. The latter also passes at $i^*$. At the live second entry the signed readings are $1$ and $-1$. [The closed model](HPReturn.lean#L77) uses [polar_closed](../polarization/RHPolarSelection.lean#L111), [polar_recover](../polarization/RHPolarSelection.lean#L34) and the public theorem. It exhibits two incompatible column outputs on the same graph witness.

## The Hilbert–Pólya goal

The [paired transport](../hp-transport/README.md) retains both signs as orthogonal states at nonzero displacement. On the [repeated edge](../hp-transport/HTEdge.lean#L56), it also admits an extra zero and distinguishable outputs for a single input. The [observable restriction](../hp-observable/README.md) tests each slot against the directions missed by its original family. On this edge those two families [coincide with the domain and range](../hp-observable/HOForth.lean#L54) of the old forward relation. The [resulting action](../hp-observable/HOReturn.lean#L27) agrees with its algebraic adjoint and has exactly the two signed values satisfying $h^2=1+pp^*$. The independent one-step diagonal sum vanishes at exactly the same shifts $d=ih$.

The [prime-walk result](../hp-prime/README.md) identifies those signed states with the original trace zeros at a prime endpoint. It [constructs](../hp-prime/HJCenter.lean#L32) the centered ordinate $\lambda=h/2$ and point $s=\tfrac12+i\lambda$. At either signed value, every odd power of that prime repeats the zero and every even power misses it. Counting returns as separate states would count the same value repeatedly without a proof of independence.

The [joined action](../hp-join/README.md) gives a graph for each doubled finite order, fixed before any spectral test. Keeping the common vertex free supplies both partners on the observable space. The action is total, is single-valued by rows and equals its algebraic adjoint there. At $d=ih$ [the finite trace vanishes](../hp-join/HKTrace.lean#L54) exactly when some order has an eigenstate at $h$ with scalar weighted inputs and a live midpoint.

The [midpoint result](../hp-midpoint/README.md) follows one unit test through successive outputs. Restrict the action to the family of tests determined by these readings. Totality and algebraic adjoint equality survive. Every eigenstate now has scalar weighted inputs and a live midpoint. At fixed $h$ the first reading determines both slots by rows. At a prime the trace is $\langle TN,TN\rangle-h^2$ for the supplied unit test $N$.

The [finite converse](../hp-return/README.md) recovers every visible eigenpair itself. For each nonempty order the trace vanishes exactly at the eigenvalues of its determined action under $d=ih$. Each eigenvalue is nonzero.

[Two boundary measurements](../hp-source/README.md) recover the whole trace at every displacement. On one open graph the unique change at the join that returns both readings equals the scaled sum from the two unit trials. Zero change gives the eigenvalue test on that graph's own double.

[Testing two shifts](../hp-variation/README.md) relates the change in the trace and midpoint readings to the pairing of the trials. At a trace zero, the first-order position returns precisely when the jump $t$ satisfies $t x^*=\langle\Phi,\Phi\rangle$, where $x$ is the original midpoint. The measured mass is positive. For a general source $\Delta$ the jump is zero exactly when $\langle\Delta,\Phi\rangle=0$. The [arithmetic comparison](../hp-coefficient/README.md) identifies this jump with the linear coefficient of the original finite trace in $z=d^2$. For every self-adjoint shift the same two traversals give $t v^*-V\tau^*=\langle\Phi,\Phi\rangle>0$, where $v$ is the midpoint, $\tau$ the trace and $V$ the linear coefficient of $v$. At a trace zero this forces both $t$ and $v$ to be live.

[Signed projections](../hp-weight/README.md) recover the original trial as the first slot of both eigenstates. Each slot carries equal mass. The unit observation projected onto either sign has weight $v/(2t)$, independent of the representative. The two components add to the position component against every test. Their total weight is at most one. Equality means the two components together recover the entire observation. At $1+i$ each contributes exactly $1/2$. The [seventh-power calculation](../hp-weight/SEVENTH.md) gives a concrete test for the completion. In coordinates built by successive quadratic extensions, the visible pair carries weight $1/7$ and recovering more eigenvalues requires a cubic root outside that tower.

[Prime repetition](../hp-repetition/README.md) determines the weight at every zero of a prime power. For count $a$ the two arithmetic readings satisfy $t=av$ even away from zeros. At a zero this forces $1/(2a)$ per sign. The [seventh power](../hp-repetition/HXSeventh.lean#L42) leaves exactly $6/7$ of the unit mass. For every finite order the [trial tested against itself](../hp-repetition/HXLift.lean#L19) also supplies a self-conjugate signed lift at each aligned trace zero. The [sum of signed components](../hp-aggregate/README.md) now gives an exact criterion. On one order at positive count $a$, any family of $k$ distinct signed eigenvalues recovers the unit if and only if $k=2a$. The same count is necessary and sufficient for agreement up to a common aligned factor on those modes to determine agreement throughout the midpoint family. Whether there are enough distinct signed eigenvalues is a separate existence question. At the seventh power the original pair alone is insufficient.

[The residual orbit](../hp-residual/README.md) recovers exactly the part of the midpoint family perpendicular to any finite list of distinct observed modes. The projection onto this part commutes with the action. Its restriction retains the algebraic adjoint equality and exactly the old eigenpairs apart from the listed values. At the seventh power, removing the two old signs gives a column of squared norm $6/7$. Its first successor is a new direction over the original scalars.

[The mixed observation test](../hp-common/README.md) asks for local observers reading one another's projected components at a common signed value. Each starts at the other component's original midpoint reading and has the signed step law on the local orbit. The two outputs reverse exactly when the repetition counts agree. The prime and its seventh power fail this comparison together. Any common action preserving these tests must account for the change of midpoint or the way the orders are compared.

[Preserving all pairings at a shared signed value](../hp-scale/README.md) forces any total match of aligned midpoint readings to act by one multiplier $c$. From count $a$ to count $b$ the necessary and sufficient condition is $b\,cc^*=a$. The earlier mixed test then forces the reverse multiplier to be the inverse. Requiring a positive image of the unit gives a unique transfer by rows, consistent through every intermediate order at that value. Rotating the two maps in opposite directions also passes the pairing and inverse tests. The following step tests the comparison on sums of distinct modes.

The [finite family draft](../hp-family/README.md) starts from a list of signed values on the source. A relation into the target midpoint family can preserve all pairings and one step exactly when every listed value also occurs there. The test on a prime power can be made by the original prime walk, before choosing target columns. On the listed spans the positively oriented comparison composes and preserves the full pairings. Its loss of squared norm on an arbitrary source input is precisely the squared norm of the perpendicular remainder when the image is confined to the selected span. At the first and seventh powers the two signs exhaust the first family and leave $6/7$ of the seventh midpoint's mass. The remaining question is how a comparison on the remaining directions could be forced by the underlying observations.

Here a common domain would mean that columns recovered on different orders have a consistent identification. Each proposed identification must respect the existing pairings and the next column. The finite comparison supplies that identification on a shared list after choosing the positive orientation. Which lists and which perpendicular directions can be retained together still requires an argument.

The eventual target is one densely defined self-adjoint operator $H$ with discrete spectrum determined independently of the zeros. In conventional notation its spectrum must equal the following multiset, including both signs, orders of vanishing and no extra spectrum.

$$
\operatorname{Spec}(H)=\left\{-i(\rho-\tfrac12)\;\middle|\;
  \zeta(\rho)=0,\quad 0<\Re\rho<1\right\}.
$$

With $d=2s-1$ our signed scalar $h$ has **twice** the target normalization. Extending the finite actions to one common domain, proving full adjoint equality there and establishing the correspondence with multiplicities remain open. An arithmetic comparison must account for the [extra finite trace zero](../zeta-axis/IDENTIFICATION.md#L72) and separate the Riemann factor if a Gaussian product occurs. The cyclic determinant is an exploratory calculation. There is no assumption that a cyclic family, a particular refinement or any external spectral theory is selected.

## Verification

**2026-12-18** · Fresh guarded replay passed for 101 source files and 6,558 declarations. The independent general proof checked 2,741 theorems without native natural numbers or the field model. The full replay recorded 5,185 theorem statements, verified the locked input and rejected the corrupted proof. All 14 local declarations reported no axioms. The inventory check and 25 package tests passed.

The inherited foundation comprises 82 host declarations, 14 project primitives and 13 additional generated recursors. No new host dependency entered the general proof.

Run from the RH copy. The guarded steps require the [prepared compiler and proof archive](../polarization/README.md#verification). The checker waits for the shared guard. Both allocation and RSS are limited to 9,536 MiB.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hilbert-polya/check_hp.py --build HPReturn.lean
python3 -B hilbert-polya/check_hp.py --replay
python3 -B hilbert-polya/check_hp.py --inventory
python3 -B hilbert-polya/test_hp.py
```

The [checker](check_hp.py) pins the [incidence source manifest](../verification/incidence-line/summary.json), checks local imports, validates the original 3,266 selection dependencies and checks the three binder domains in the kernel. It replays the general closure separately from the closed model, records the full theorem statements and attempts to submit a corrupted proof. The [controls](test_hp.py) also exercise altered inputs, missing witnesses, hidden dependencies and one-sided comparisons. The small coordinate tests supply no proof data.

The [dependency inventory](../verification/hilbert-polya/summary.json) records the rules inherited from the locked selection, example users and downstream consumers. The [kernel ledger](../verification/hilbert-polya/kernel.json.gz) contains the dependency edges and statements. The [replay log](../verification/hilbert-polya/replay.txt) records the checks. Native arithmetic for the closed instance enters through `polar_closed`. The general result uses no model, extra premise, native arithmetic or new host rule. Lean's inherited logic, binding, reduction and kernel remain in use. Eliminating each inherited rule requires an internal derivation and a replay with its old supplier disabled. No such elimination is claimed here.
