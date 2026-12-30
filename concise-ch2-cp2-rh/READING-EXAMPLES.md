# Two independent checks on displacement

These arguments use classical complex arithmetic and the intermediate value theorem. They are outside the Lean replay.

Fix $e=(1,0)$, $f=(0,1)$, the blank $o=0$ and the common contact $d=(1,1)$. Write $x\equiv_k a$ for agreement on $A_k$ and $S(x,u)$ for `LocalStep Q e f x u`. Consider

$$
Q(k,e),\quad a\in A_e,\quad x\equiv_k a,\quad S(x,u),\quad S(a,v)
\quad\Longrightarrow\quad u\equiv_k v.
$$

The **axis check** restricts $x$ to $A_f$. The **diagonal check** restricts $k$ to $d$. Both examples satisfy the equality with `EchoContact`, both incidence searches, the two self-contacts, the blank and orthogonality conditions, and separation by the two marked readings. Both admit a `PathTurn` and a step at every point. Each passes one check and fails the other at these marks. The [equivalence with geometric reading laws](DIAGONAL.md) makes this a test of the two remaining laws separately.

## The two readings

On $\mathbb C^2$ put $a=x_1\overline{y_1}$, $b=x_2\overline{y_2}$ and $h(x,y)=a+b$. In each example define $Q(x,y)$ by $B(x,y)=1$.

1. Set $g(x)=|x_1\overline{x_2}-x_2\overline{x_1}|^2/\|x\|^4$ for $x\ne0$ and $g(0)=0$. Take $B(x,y)=h(x,y)(1+g(x)g(y))$.
2. Take $B(x,y)=h(x,y)(1+2|a||b|/(|a|+|b|)^2)$, with value zero when $a=b=0$.

In both examples $B$ is conjugate symmetric and $B(\lambda x,\mu y)=\lambda\overline\mu B(x,y)$. It equals $h$ times a positive real factor between 1 and 2. Indeed $|x_1\overline{x_2}-x_2\overline{x_1}|\le 2|x_1||x_2|\le\|x\|^2$. Thus orthogonality is unchanged. Also $B(x,e)=x_1$ and $B(x,f)=x_2$.

## Directions and agreement

For linearly independent $k,x$, solve $h(k,t(s))=s$, $h(x,t(s))=1$ for real $0\le s\le2$. The solution varies continuously. The real difference $B(k,t(s))-B(x,t(s))$ is continuous, negative at 0 and nonnegative at 2. In the second example the denominator for the first pair cannot vanish for $s>0$, and $|B(k,t(s))|\le2s$ gives continuity at 0. Thus the readings coincide at a positive value somewhere on the interval. Divide the test by that value for a common contact.

For nonzero $k$, the test $k/B(k,k)$ contacts $k$. A scalar multiple $\lambda k$ shares a contact with $k$ only if $\lambda=1$. If $x$ is independent of $k$, its row differs from that of $k$ by testing on a suitable multiple of a vector perpendicular to $k$. Consequently (4) gives $A_k=\mathbb C k$ for $k\ne0$, and $A_0$ is the entire space. For $k\ne0$, (5) gives

$$
x\equiv_k y\quad\Longleftrightarrow\quad B(x,k)=B(y,k).
$$

Indeed, any nonzero reading $c$ gives a contact at $k/\overline c$, and a zero reading gives none. This also answers the single-direction search, with the blank reference handled by testing the input on its own ray if live. The common-contact argument answers the second search. The two marked readings separate points. The stated blank, orthogonality and self-contacts follow directly.

## Contact recovery and the turn

For a nonzero reference $r$ and $\lambda\ne0$, the paths `ContactPath Q r (λr)` are exactly $x\mapsto\lambda x$. In a shared contact from $r,\lambda r$, the new test lies on the ray of the old test $t$ and must equal $t/\overline{\lambda}$. The other output, lying on its input's ray, must therefore be the same multiple $\lambda$ of that input. Repeat this at the second contact. Conversely, for live $x$ choose an intermediate point outside the rays of $r$ and $x$. The two common contacts just proved, with their rescaled tests, give the path. The blank pairs with itself. The same test rescaling proves `KeepsShared`.

For live $k$ put $v=k/B(k,k)$. If $Q(k,x)$, then $Q(v,k)$ and $x\equiv_k v$. For any live $y\in A_k$, choose $\lambda\ne0$ with $\lambda^2 y=v$ using a complex square root. Put $r=\lambda y$. Then $v\in A_r$, the comparison from $r$ to $v$ keeps shared contacts and its path takes $y$ to $r$. This proves `EchoContact Q k x`. The converse follows by testing agreement at $k$ and using symmetry, including for the blank.

Let $Jx=(\overline{x_2},-\overline{x_1})$. Direct substitution gives $B(Jx,Jp)=B(p,x)$ in both examples. For the first, $g(Jx)=g(x)$. For the second, the two coordinate products are interchanged and conjugated. The output $Jx$ is silent on $A_x$, including at the blank. If $Q(p,f)$, $Q(q,e)$ and $q$ is silent on $A_p$, then $p=(s,1)$ and $q=(1,-\overline s)=Jp$. In `PathMatch` any proposed image of $e$ reached from $e$ is a nonzero multiple $\lambda e$ by the directions clause. All its paths therefore act by that same $\lambda$. Now $B(\lambda Jx,q)=B(\lambda p,x)$ proves the comparison. Thus $Jx$ supplies `PathTurn Q f e x (Jx)` for every $x$.

The two path orders from $e$ also agree by commutativity of the scalar multipliers. The point $c=(1,-1)$ contacts $e$ and is silent on the direction of $d$ in both examples. These examples therefore keep the other geometric conditions at the chosen marks.

## Computing the two checks

The common contact of $e,f$ is uniquely $d$. In both examples $B(se,d)=B(sf,d)=s$. The four intermediate points of the step diagram at $(s,t)$ are consequently

$$
se,\quad sf,\quad (1,s),\quad L(s)e,\qquad L(s)=B((1,s),d).
$$

Each reading forces the listed point, and these points witness the step. The unique output is $(L(s),t)$.

In the [static version](diagonal/RHDiagLaws.lean#L20), the axis check is transfer of a reading with first input $e$ to $d$, and the diagonal check is association with the unit. The two implications in the [converse](diagonal/RHDiagLaws.lean#L62) use the two restrictions separately.

**First example.** Since $g(d)=0$, the step adds $e$ and the reading at $d$ increases by 1. This proves the diagonal check. Put $x=if$, $k=u=(1,i)$, $a=e$, $v=2e$. Then $u,v$ are the two step outputs. We have $Q(k,e)$, $Q(k,if)$ and $B(x,k)=B(a,k)=1$. But $g(k)=1$, so $B(u,k)=4$ and $B(v,k)=2$. The test $k/2$ distinguishes the outputs. This fails the axis check.

**Second example.** For the axis check write $x=sf$, $k=(1,t)$. Then $a=(s\overline t)e$ is forced by agreement, $u=(1,s)$ and $v=L(s\overline t)e$. The two coordinate products for $(u,k)$ are $1,s\overline t$, exactly those for $((1,s\overline t),d)$. Thus $B(u,k)=L(s\overline t)=B(v,k)$. For the diagonal check use $k=d$, $x=(1,-1)$ and $a=0$. Both inputs read zero at $d$. Here $L(1)=3$ and $L(0)=1$, so $u=(3,-1)$ and $v=e$. Their readings at $d$ are $2(1+6/16)=11/4$ and $1$. The test $d$ itself distinguishes them.

The separation concerns the two checks at the specified marks. It makes no assertion about solutions with other markings or about the full compact-dual geometry.
