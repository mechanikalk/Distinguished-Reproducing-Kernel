# A 64-point table with many directions of agreement

This is a mathematical argument outside Lean. In the [normalized criterion](exact/RHExactCriterion.lean#L22), retain existence of a live direction of agreement for each pair and drop only its uniqueness for distinct rows. The following table satisfies the resulting conditions. It has a live point that misses itself, so excluding universal self-contact does not restore uniqueness.

## Construction

Use $F=\mathbb F_4=\{0,1,\omega,\omega^2\}$ with $\omega^2=\omega+1$. Each nonzero element has cube 1. Let the 21 ray labels be $E$, $S_c$ and $T_{ij}$, with $c,i,j\in F$. A point is either the blank $0$ or $gR$ for $g\in F^\times$ and a label $R$. Write $0R=0$ and $R=1R$. There are $1+3\cdot21=64$ points.

Define a symmetric table $M$ on labels by
$$
\begin{aligned}
M(E,E)&=M(E,T_{ij})=M(S_c,S_b)=1,\\
M(E,S_c)&=0,\\
M(T_{ij},S_c)&=j+c,\\
M(T_{ij},T_{pq})&=1+i+p.
\end{aligned}
$$
Set $B(gR,hU)=gh\,M(R,U)$ and $Q(x,y)\iff B(x,y)=1$. Every diagonal entry of $M$ is 1. Hence every nonblank point $gR$ contacts $g^{-1}R$. Take $e=E$. We have $Q(e,e)$, $\neg Q(e,0)$, $Q(\omega e,\omega^2e)$ and $\neg Q(\omega e,\omega e)$.

## Directions and readings

For any two different labels $R,U$, the ratios $M(R,V)/M(U,V)$ with both entries nonzero attain every nonzero value.

* For $E$ against $S_c$ or $T_{pq}$, vary $j$ or $i$ in $V=T_{ij}$.
* For $S_c,S_b$ with $c\ne b$, use $(j+c)/(j+b)$ at $T_{ij}$. For $r\ne0,1$ take $j=(rb+c)/(1+r)$. Both entries are nonzero. Any $S$ column gives 1.
* For $T_{ij},T_{pq}$ with $i\ne p$, the same calculation uses the shifts $1+i,1+p$ in the first index of a $T$ column. If $i=p$ then $j\ne q$, and one uses the shifts $j,q$ in an $S$ column. The $E$ column gives 1 in both cases.
* For $S_c,T_{pq}$ the two entries at $T_{ij}$, namely $j+c$ and $1+i+p$, vary independently.

For $gR,hU$ on different rays choose ratio $h/g$ and scale the test $V$ by $1/(gM(R,V))$. This gives a common contact. Choosing another nonzero ratio and scaling in the same way distinguishes their rows. Distinct live multiples of one label have disjoint nonempty contact sets.

Thus [equations (4) and (5)](Directions.lean) give $A_0$ equal to the whole set and $A_k$ equal to the ray of $k$ including the blank for live $k$. For such $k$,
$$
x\equiv_k y\quad\Longleftrightarrow\quad B(x,k)=B(y,k),
$$
by testing all nonzero multiples of $k$. At the blank reference, agreement is row equality. This also verifies the boxed recognition law.

Points on different live rays agree at a common contact. For a pair on one ray, or a pair containing the blank, take a live test silent on the nonblank ray. For $E$ use any $S_c$, for $S_c$ use $E$, and for $T_{ij}$ use $S_j$. For two blanks any live test works.

## Exact return of each cell

For $a\ne0$ and $\lambda\ne0$, the [path](incidence/RHIncidencePath.lean#L17) based at $a$ with parameter $\lambda a$ sends exactly $x$ to $\lambda x$. In a shared contact the old test $t$ must become $\lambda^{-1}t$ since it stays on its own ray and contacts $\lambda a$. The output on the other input's ray must then be scaled by $\lambda$ as well. Apply this twice. Conversely, for a live input take an intermediate ray distinct from the rays of $a$ and $x$. The two common contacts exist by the ratio calculation, and scaling the tests realizes both steps. The blank corresponds only to the blank.

Any [comparison probe](incidence/RHIncidenceTests.lean#L25) with this live base must itself send $a$ to a nonzero multiple $\mu a$ by the direction and contact clauses of the path. It therefore acts by $\mu$ everywhere. For each test $t$ the returned test $\lambda^{-1}t$ retains every direction of $t$ and
$$
B(\mu\lambda x,\lambda^{-1}t)=B(\mu x,t).
$$
This proves [exact change](exact/RHExactCell.lean#L22) for every nonzero multiplier.

For any live $k$ and any $x$, put $v=(B(x,k)/B(k,k))k$. Then $x\equiv_k v$ and $Q(k,x)\iff Q(v,k)$. If $v=0$ the blank clause applies. Otherwise, for every live $y\in A_k$ write $v=qy$ and put $\lambda=q^2$. Since $\lambda^2=q$, setting $a=\lambda y$ gives $v=\lambda a$ and the required exact path from $y$ to $a$. This verifies [returned cells](exact/RHExactCell.lean#L31).

## Why composition still holds

Every silent $f$ having a common contact $d$ with $e$ is $gS_c$ with $g\ne0$. Necessarily $d=T_{pq}$ and $g(q+c)=1$. Identify $z,v\in F$ with $ze,ve$ on the first ray. **Every** [reading](diagonal/RHDiagCross.lean#L21) $C_d(e,z,v)$ holds. Take
$$
t=zf,\qquad x=T_{ij},\qquad j=c+zg,\qquad i=1+p+v.
$$
Then $t\in A_f$ and
$$
B(t,d)=z,\qquad B(x,e)=1,\qquad
B(x,f)=g(j+c)=zg^2=B(t,f),\qquad B(x,d)=v.
$$
These four values give exactly the four agreements in the reading. The hypotheses of the composition implication place $z,v$ on the first ray, so its conclusion always holds. In particular the unit reading can have several different output rows.

## Where selection fails

The distinct rows of $e$ and $\omega e$ agree at every live $S_c$ and at no other live ray. No one direction contains these four rays. Uniqueness of agreement therefore fails independently of the choice of mark. By the [necessity theorem](exact/RHExactNeeded.lean#L51) this table admits no normalized solution. This last inference uses the Lean theorem as a mathematical implication. The finite construction and its verification above are outside the kernel replay.

## Testing the two orders

The [executable check](audit/test_agreement_example.py) verifies every ordered pair, every live comparison path used above and all 816 admissible triples of references. The [two-way composition law](probe/RHProbeCriterion.lean#L22) fails. Take $k=d=T_{01}$, $f=S_0$, $a=z=v=e$ and $b=u=0$. The readings $C_d(e,0,e)$, $C_d(e,e,0)$ and $C_d(e,e,e)$ all hold. The reverse implication would give $C_d(0,0,e)$. Its witness would have to be silent on both $e$ and $f$. Only the blank has these two readings, and it disagrees with $e$ at $d$.
