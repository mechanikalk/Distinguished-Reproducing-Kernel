# The adjoints, the second replacement and the first blank

**What happens at step two?** There is a pair of reached scalar rows whose multiplications are skew-adjoint and mutually inverse. Their Hermitian pairing is the self-adjoint scalar $-1$ in both orders. Evaluating the compact table on this pair produces the blank at step three. The blank is still absent at step two.

There are three different questions about recovery.

| Information and rule | Finding | Evidence |
| --- | --- | --- |
| Inputs and outputs confined to generated rows | Even their entire history leaves contact on the original named plane undetermined. | [Restricted swap](TraceStages.lean#L27) |
| Every original input allowed, retained outputs only, using the blank test of §10 | Exact reconstruction of contact first works at step three. | [Decoder threshold](TraceBlank.lean#L134) |
| Same inputs and retained outputs, allowing a different test | Step one fails. A different test becomes available at step two. The proof below recovers contact from it. | [One-step obstruction](TraceOne.lean#L238), [second-step test](TraceStages.lean#L71). The final reconstruction from this test is a mathematical argument, still outside Lean. |

These results concern the §8 replacement in the manuscript at the proof revision `0ad262952`. They do not change the datum, the observation in §6, the meaning of a stage, or the first occurrence in Theorem 8.4.

## The information retained

In the coordinates recovered by the paper, $P=F^2$, $F=E(i)$, and $h$ is positive definite and linear in its first argument. The ordered field $E$ has square roots of its positive elements. Write $\rho(x)=h(x,x)$ and identify a scalar $a$ with the point $ae$ on the chosen unit line. The unit is recovered below. The two readings in this notation are
$$
K(x,y)=(1+h(x,y))^3 e,\qquad
L(x,y)=\operatorname{inv}_0((1-h(x,y))^3)e.
$$
The reciprocal of zero here is zero. In the paired replacement $\mathcal F(U)$ the compact arguments belong to $U$. The partner arguments belong to matched spheres of squared radii $\rho(x)/(1+\rho(x))$ for $x\in U$. In particular a raw evaluation of the partner table at a pole is never a matched evaluation. See [PairedOutputs](../arrow-of-time/ArrowPaired.lean#L295).

Put $U_0=\{e\}$, $U_{j+1}=\mathcal F(U_j)$, $H=\bigcup_j U_j$, and
$$
T_U(x,y,z)\iff z\in U\cap\mathcal F(\{x,y\}),\qquad
G_U(x,y,z)\iff x,y\in U\ \land\ T_U(x,y,z).
$$
The §10 trace is $T_H$. The [existing reconstruction](../arrow-of-time/ThermalReconstruction.lean#L298) keeps the original input domain. Its [restricted variant](../arrow-of-time/ThermalReconstruction.lean#L155) recovers compact contact on $H$. Testing $T_{U_2}$ at arbitrary original positions goes beyond observing the evaluations that actually occurred in making $U_2$.

## The exact role of the two adjoints

The [turn theorem](../reciprocal-return/RRTurnCycle.lean#L21) supplies a skew-adjoint quarter-turn $J$ with $J^2=-I$ self-adjoint. Its four successive applications are compositions of an operator on points. The [replacement](../arrow-of-time/ArrowPaired.lean#L358) acts on collections of outputs. These are different iterations. In particular the turn theorem has no stage index. Both kernel faces respect conjugation on interchanging arguments. The distinction between self-adjoint and skew-adjoint operators belongs to the actions on the recovered plane.

The same distinction is visible in the construction already used for the third replacement. In the notation of [the two inverse shifts](../arrow-of-time/ArrowPaired.lean#L190), put
$$
v=\frac{1+i\sqrt3}{2},\qquad p=v/2,\qquad A=1-p,\qquad q=1-A^{-1}.
$$
Then $\bar A=vA$, $v^3=-1$, $|p|^2=1/4$, $|A|^2=3/4$ and $|q|^2=1/3$. The matched spheres for $e$ and $8e$ have squared radii $1/2$ and $64/65$. Their product $32/65$ exceeds both squared moduli. Interpolation with the same first vector realizes the two partner readings
$$
X=A^{-3},\qquad Y=A^3.
$$
Thus $Xe,Ye\in U_2$. Here are the two simultaneous identities in the original construction.
$$
XY=1,\qquad X\bar Y=(\bar A/A)^3=-1.
$$
The first gives $Y=X^{-1}$. Dividing the second by the first gives $\bar Y=-Y$ and conjugating the inverse gives $\bar X=-X$. Conversely, on a reciprocal pair either skew identity implies both, and forces the pairing $-1$. Both orders now have compact value $(1-1)^3e=0$. The product $XY=1$ and the pairing $X\bar Y=-1$ must be kept distinct.

[The operator calculation](TraceAdjoints.lean#L89) checks on arbitrary vectors $r,s$ that
$$
h(Xr,s)=h(r,-Xs),\qquad h(Yr,s)=h(r,-Ys),\qquad h(-r,s)=h(r,-s).
$$
In particular skew-adjointness does not require the multiplier to be a unit quarter-turn. Here $X=8i/(3\sqrt3)$, $Y=-3i\sqrt3/8$, and $|Y|^2=27/64$.In fact $X$ already occurs at step one, since $|p|^2=1/4$. If $Y$ also occurred then, $K(Xe,Ye)$ would give a blank at step two, contradicting the exclusion theorem.

For **every generated stage** $U$, the [joint theorem](TraceStages.lean#L94) proves all of the following equivalent on one and the same solution.

1. $U_2\subseteq U$.
2. $-8e\in U$, the exceptional test in [ThermalObservability](../arrow-of-time/ThermalObservability.lean#L63).
3. $U$ contains a reciprocal pair of skew-adjoint scalar rows.
4. Some output label of $T_U$ occurs on a pair and on no singleton.
5. $0\in\mathcal F(U)$.

The sign in item 2 and the pair in item 3 are different witnesses. This equivalence compares the stages at which they are available. Nor does it assert that every pair producing zero consists of skew reciprocals. For example $e,-e$ also produce zero. The exclusion [thermal_second_no_blank](../arrow-of-time/ThermalThree.lean#L251) rules out item 3 at $U_1$. The factorization above proves it at $U_2$. The [cut argument](TraceAdjoints.lean#L160) uses comparability of generated stages to give the equivalence for all of them.

## What cannot be recovered

**Using the blank as an output.** For $T=T_U$ the original test is
$$
B_T(x,y)\iff\exists b\;\left(T(x,y,b)\ \land\
     \forall z\,\big(T(b,b,z)\Rightarrow\forall a\,T(a,a,z)\big)\right).
$$
If $U$ contains $U_1$, the common singleton output is the unit. A singleton producing only the unit identifies the blank as an *input*. Indeed every nonzero input has a nonunit singleton output in common with the first stage, by transferring a diagonal to the larger of two matched spheres. [TraceBlank](TraceBlank.lean#L89) proves that $B_T$ detects compact contact precisely when the blank is also a retained output. The test is universal at $U_0$, empty at $U_1,U_2$, and exact from $U_3$ on. The same sharp cutoff holds for recovery of $Q$ by the existing normalization of this test.

**Restricting the inputs.** A perpendicular unit $f$ supplies $x=f+e$ and $y=f-e$. Only $x$ contacts $e$. Swapping $x,y$ fixes the scalar line pointwise. Every generated position lies on that line, so the swap preserves every $G_{U_j}$ and even $G_H$. It changes the contact relation on the original names. This is an obstruction to a reconstruction of ambient contact that respects renaming. It leaves open an abstract reconstruction up to a new choice of names off the generated line.

**Keeping all inputs at step one.** Both $x$ and $y$ have squared radius two. Any input of squared radius at least one has a matched sphere large enough to realize every member of $U_1$, including $8e$. Its first-stage trace over any pair containing it is therefore all of $U_1$. The swap above preserves even $T_{U_1}$ and changes contact with the fixed unit. The [Lean involution](TraceOne.lean#L134) works on rows, so the proof makes no choice of a representative. Neither the unit nor the first stage alone can encode ambient contact.

## Can a different test recover contact before the blank?

The following argument is for $T_{U_2}$ on **all** original input pairs. It is an inverse problem with the whole ternary relation available. It makes no claim that two applications of $\mathcal F$ execute the reconstruction.

### A second-stage label visible only on pairs

This part has a Lean proof in [TraceLabel](TraceLabel.lean#L244) and [TraceCross](TraceCross.lean#L71). Write $T=T_{U_2}$. A qualifying label $k$ satisfies
$$
(\exists x,y\ T(x,y,k))\quad\land\quad(\forall a\ \neg T(a,a,k)).
$$
For existence alone let $B=(7+i\sqrt{15})/8$ and $C=\bar B$. Then $BC=1$ and $|1-B|^2=|1-C|^2=1/4$. On the first matched sphere we therefore obtain both $x=B^3$ and $y=C^3$ as inverse cubes. Now
$$
B^3+C^3=(7/4)^3-3(7/4)=7/64,\qquad
1+x\bar y=1+x^2=x(x+y).
$$
Consequently $\kappa=(1+x\bar y)^3$ has modulus $(7/64)^3<1/8$. Its label $k=\kappa e$ belongs to $U_2$. A compact diagonal has modulus at least one. A matched partner entry has modulus greater than $1/8$ since $|h(u,v)|<1$ in the open ball. Thus the label occurs on a pair and on no singleton. No square root of 15 is supplied as a premise to the Lean proof.

For **any** qualifying label, put $R(x,y)\iff T(x,y,k)$. A partner pairing between two spheres of squared radii $s\le t$ has squared modulus at most $st\le t^2$. Interpolation realizes the same pairing on the larger sphere alone, including the zero pairing. Such an output would occur on a singleton. Compact diagonals are excluded too. Therefore
$$
R(x,y)\iff K(x,y)=k\ \lor\ K(y,x)=k .
$$
The exact cutoff follows too. Every output in $U_1$ is forced by the singleton $e$. Thus no stage contained in $U_1$ has a qualifying label. The label produced above keeps its property in every stage containing $U_2$, since it was already retained and no singleton could force it. These are the two cases of the generated-stage cut. This is the boundary of the formal proof of the alternative test.

### Recovering axes without counting common neighbors

**Mathematical argument beyond the Lean check.** Write the qualifying label as $k=\kappa e$ for verification. It differs from zero by Theorem 8.4 and from the common singleton label $e$ by construction. Since the two arguments can be interchanged,
$$
R(x,y)\iff h(x,y)\in W,\qquad
W=\{w:(1+w)^3\in\{\kappa,\bar\kappa\}\}.
$$
An actual occurrence supplies one root. Conjugation and multiplication of the root by the two primitive cube roots of unity give all the others. The primitive roots exist in $F$ since $\sqrt3$ exists in $E$. No general cube root operation is required. Thus $0\notin W$ and $N=|W|$ is three or six. Each orbit of shifted roots sums to $-3$, so
$$
\sum_{w\in W} w=-N,\qquad cW=W\ \Longrightarrow\ c=1 .
$$
The second claim follows by summing in the ordered field extension, which has characteristic zero. In particular the conjugate ambiguity leaves the sum unchanged.

Write $R_x$ for the full row of $x$. Only zero has an empty row, since $h(x,\cdot)$ is onto for each live $x$. For independent $x,y$ we can prescribe their two pairings against one vector arbitrarily by solving the invertible two-by-two system. Prescribing a member of $W$ and zero separates their rows. For $y=cx\ne0$, equality of rows would give $cW=W$, hence $x=y$. Quotienting by equality of full $R$-rows therefore recovers precisely the original points, including when the input uses repeated names.

For live $b$ define the axis through $b$ by a trace-only test.
$$
x\in D_b\quad\Longleftrightarrow\quad
\exists t\ \big(R_t\ne\varnothing,\ R_t\cap R_b=\varnothing,\
                                       R_t\cap R_x=\varnothing\big).
$$
Independent vectors always have a common neighbor by the same simultaneous prescription. So any witness $t$ is parallel to $b$ and, if $x\ne0$, parallel to $x$. Conversely suppose $x=cb$. Choose $d\ne0$ outside the two finite sets $W/W$ and $c(W/W)$, where $W/W=\{w/v:w,v\in W\}$. The scalar field is infinite. Then $t=db$ has the required disjointness. This also handles $x=0$. Hence $D_b=Fb$. No numerical bound on a neighborhood is needed.

### From axes to addition

For $a=h(x,b)$ we have
$$
R_x\cap D_b=
\begin{cases}
\varnothing,& a=0,\\
\{\overline{w/a}\,b:w\in W\},&a\ne0 .
\end{cases}
$$
The stabilizer computation gives equality of these restricted rows exactly when the two pairings against $b$ agree. Write this relation as $\equiv_b$. Silence on $D_b$ means orthogonality to $b$.

To read differences, use any live target $d$, any live $f$ silent on $D_d$, and any $k'$ active there. Use the simultaneous projection of the manuscript,
$$
(r,s)\longrightarrow(a,b)\quad\Longleftrightarrow\quad
r\equiv_f s,\quad a,b\in D_d,\quad r\equiv_{k'}a,\quad s\equiv_{k'} b.
$$
Take the equivalence generated by these arrows. Each arrow preserves the difference since $r-s$ and $a-b$ both lie in $D_d$ and pairing against $k'$ separates this line. Conversely put $d=r-s\ne0$. If $s\notin Fd$, take nonzero $f\perp d$ and $k'\perp s$. This projects $(r,s)$ to $(d,0)$. If $s\in Fd$, first displace both entries by the same nonzero $f\perp d$. The displaced pair projects back to the original pair using $k'=d$ and falls in the preceding case. A diagonal pair projects to $(0,0)$ using a live target perpendicular to its entry and that target as active test. This includes $(0,0)$. Thus equivalence of pairs means equality of differences. In particular $x+y=z$ iff $(z,x)$ is equivalent to $(y,0)$.

### Recovering the sign and scale of contact

For $y\ne0$ put $S=R_x\cap D_y$. A test involving only the recovered addition is
$$
Q(x,y)\quad\Longleftrightarrow\quad
S\ne\varnothing\quad\text{and}\quad \sum_{z\in S}z=-|S|\,y.
$$
Set the test to false for $y=0$. For $a=h(x,y)\ne0$, the $N$ distinct members of $S$ sum to $-Ny/\bar a$, so the test is equivalent to $a=1$. The sum is over row classes. It can be expressed by listing all three or all six distinct members and adding each once. The resulting relation is the same for every qualifying label. One can quantify existentially over them without making a distinguished choice. The unit is the common singleton output, so §6 applied to the recovered $Q,e$ gives the two prescribed ordered tables.

The skew-adjoint and self-adjoint identities hold in this recovery because it gives the original relation entry by entry. Transposing both tables preserves every unordered trace. What supplies the ordered convention in the last step is the specified observation in §6. The trace alone cannot decide between a prescription and its transpose.

## Verification and scope

The proof files import only the existing Arrow development and each other. The general [entry point](TraceStages.lean#L131) accepts the same input as `polar_select`. The [closed witness](TraceStages.lean#L172) uses the existing model. The new predicates describe conclusions or tests, and none is added to the datum.

Run the following from the directory containing `two-step` with the original guarded compiler available.

```sh
python3 -B two-step/check_two.py --replay
```

The check rebuilds all 23 proof modules including the archived basis, one process at a time with a 7,500 MiB guard. It extends the pinned Arrow replay driver to include the six new modules and three additional theorem and witness pairs. The driver compares the three input binders with `polar_select`, rejects extra inputs, checks the archived dependencies and replays in empty environments. The general proof closures passed with 3,624 declarations and the closures with the witnesses passed with 6,865. All 291 earlier local declarations matched the saved ledger. The 44 additional declarations were used, and the damaged-proof checks failed as required. No new axioms, Mathlib dependency or field model enter the general arguments. The replay uses the Lean kernel. It does not certify the unformalized reconstruction above.
