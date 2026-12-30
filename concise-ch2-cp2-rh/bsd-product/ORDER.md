# One external identification for the selected curve

For $E\colon Y^2=X^3+8$, the simple trace zero and the central zero have the same order. Here is a check using the two readings of the coefficients. It **derives the sign** from the counts, so it needs no supplied root number, analytic rank, numerical special value or separate central derivative formula.

This is ordinary mathematics. The [Lean theorem](BXReturn.lean) gives the finite coefficient comparison, the bound and support. The passage to a modular form, the small table below and the analytic argument are outside Lean.

## The identification used

Identify the recovered count rows with the ordinary nonnegative integers and interpret the residue scan as the usual point count. The selected equation occurs in [class 576.e as 576.e4](https://www.lmfdb.org/EllipticCurve/Q/576/e/). We use **conductor 576** and **trivial local factors at two and three** from the [local data](https://www.lmfdb.org/L/EllipticCurve/Q/576/e/). The sign listed there is unnecessary.

Use [modularity over the rationals, Theorem 24.33](https://math.mit.edu/classes/18.783/2025/LectureNotes24.pdf#page=13). It gives the normalized weight-two newform $f$ of this curve. The unit coefficient, good factors and omitted bad factors give exactly the [one-prime rule](BXRule.lean). For example, multiplying a local series by $1-T_p X+p X^2$ gives the first-step and repeated-step equations by comparing coefficients. Read signed count rows as integers, identifying equal rows, and take the graph of the Fourier coefficients $a_m$ on positive indices. This graph satisfies the rule. By [leastness](BXLeast.lean) it contains every pair in the product. By [totality](BXReturn.lean#L22) the product supplies a pair at every positive index. Since the Fourier coefficients are single-valued, the two graphs agree up to row equality. Leastness alone would allow a relation with extra answers. We use
$$
a_1=1,\qquad |a_m|\le m,\qquad a_m=0 \quad\text{if }2\mid m\text{ or }3\mid m.
$$

For $c=2\pi/\sqrt{576}=\pi/12$, set $u=e^{-c}$ and
$$
H(t)=t f(it/24)=t\sum_{m\ge1}a_m e^{-cmt} \qquad(t>0).
$$
The [Fricke and Mellin identities, Cremona §2.8](https://wstein.org/edu/Fall2003/252/references/cremona-algs/Cremona-Algorithms_for_modular_elliptic_curves.pdf#page=30) give a sign $w\in\{1,-1\}$ with
$$
H(1/t)=wH(t),\qquad
\Lambda(1+h)=\int_0^\infty H(t)t^h\frac{dt}{t},\qquad
\Lambda(s)=c^{-s}\Gamma(s)L(E,s).
$$
Here $w$ is the negative of the Fricke eigenvalue. In this normalization the center is $s=1$. The coefficient bound gives local uniform convergence with all derivatives at positive $t$. The reflection identity transfers exponential decay to the other end of the integral.

## The finite calculation

Count affine pairs with $y^2=x^3+8\bmod p$, once each for $0\le x,y<p$. Subtract the count from $p$.

| $p$ | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Pairs | 5 | 11 | 11 | 15 | 17 | 27 | 23 | 29 | 35 |
| $a_p$ | 0 | −4 | 0 | −2 | 0 | −8 | 0 | 0 | −4 |

The only further indices between 2 and 36 coprime to six are 25 and 35. They give $a_{25}=a_5^2-5=-5$ and $a_{35}=a_5a_7=0$. Consequently **every coefficient from 2 through 36 is nonpositive**, with $a_7=-4$. [The exact tests](test_product.py) check this table by two counts and verify the following rational inequalities.

Since $1/4<c<1$ and $e^c>1+c$, we have $u<4/5$. For $0<v\le u$ put
$$
D(v)=\sum_{m\ge37,\ m\ {\rm odd}}m^2v^{m-7}.
$$
The ratio between consecutive terms is at most $(39/37)^2(4/5)^2<3/4$. Hence
$$
D(v)\le 4\cdot 37^2(4/5)^{30}<7.
$$

## The sign and the order

Differentiating at the fixed point gives
$$
H'(1)=\sum_{m\ge1}a_m(1-cm)u^m.
$$
The unit term is positive. All terms from 2 through 36 are nonnegative, since the nonzero ones begin at seven. The seventh alone contributes $4(7c-1)u^7>12cu^7$. The absolute tail is bounded by $cu^7D(u)<7cu^7$. Thus $H'(1)>0$. Differentiating the reflection at one now gives $-H'(1)=wH'(1)$, forcing $w=-1$ and $H(1)=0$.

The same estimate fixes the sign of the integrand on the entire remaining interval. Write $g(v)=\sum_{m\ge1}a_m v^{m-1}$. Then $g(u)=0$, and for $0<v\le u$,
$$
g'(v)\le -24v^5 + v^5D(v)<0.
$$
The first term is the contribution of seven. It follows that $H(t)=t e^{-ct} g(e^{-ct})>0$ for every $t>1$.

Reflecting the part of the Mellin integral below one gives
$$
\Lambda(1+h)=\int_1^\infty H(t)(t^h-t^{-h})\frac{dt}{t}.
$$
Its value at $h=0$ is zero, and its derivative there is
$$
2\int_1^\infty H(t)\log t\,\frac{dt}{t}>0.
$$
The derivative passes through the integral by exponential decay. The factor $c^{-s}\Gamma(s)$ is holomorphic and positive at one. Thus $L(E,1)=0$ and $L'(E,1)>0$.

## What a simple identification buys

The trace at two is $T(z)=3+z$. The rational exchange selects $z=-3$. Choose the same unit change $h=s-1=z+3$ in the two coordinates. Since $T(-3+h)=h$, the derivative calculation gives
$$
L(E,1+h)=T(-3+h)\,U(h),\qquad U(0)=L'(E,1)\ne0
$$
for a holomorphic $U$ near zero. This compares local orders after the change of coordinate. The datum has yet to select a map from the analytic parameter. In particular [the second column reading](BXSecond.lean) at two gives $-2$ where $a_4=0$. The [ordinary group interpretation of the generation theorem](../bsd-height/README.md#what-this-identifies-in-ordinary-coordinates) gives one free generator, so both ranks are one for this curve. The general rank equality in the [paper](https://zenodo.org/records/20807682) would require such a comparison for arbitrary curves. This argument uses features of the selected curve, including the level and the initial signs.
