# Which rational directions escape the chord test?

The first two members have the same two classes of anchor distances. Their arithmetic ranks differ. The difference appears when one asks **which rational slope data come from rational chords**.

The chord and its normalized trace comparison are [proved in Lean](BYFamily.lean). The [companion proof](../bsd-companion/README.md) also establishes the exact image of the chord and the difference in the class of $-2$. The argument below uses ordinary rational coordinates. Its external rank input is [Tate's two-isogeny formula, reviewed in §2 here](https://www.cmi.ac.in/~siddhi/Rank.pdf#page=2). No rank value from a database is needed.

## A second cubic from the same chord

Write $r=X+d$ for the actual distance from the anchor. This is $u$ times the normalized distance in Lean, where $u=d/2$. The original curve becomes
$$
E_d\colon Y^2=r(r^2-3dr+3d^2).
$$
A line $Y=mr$ through the anchor meets the curve at two further distances $r,t$ with
$$
r+t=m^2+3d,\qquad rt=3d^2.
$$
The product is exactly the normalized relation $12u^2$. Keeping the sum and the signed difference gives $V=m^2$ and $B=m(r-t)$. Consequently
$$
B^2=V\big((V+3d)^2-12d^2\big)=V(V^2+6dV-3d^2).
$$
Call this second curve $E'_d$. The calculation only uses the two measured distances. The normalized common ratio in the fit is $V/u$, so the square test here concerns the **actual** $V$.

Conversely, suppose $(V,B)$ is rational on $E'_d$, with $V\ne0$ a rational square. Take $m^2=V$ and recover $r,t$ as the two halves of $V+3d\pm B/m$. Their product is $3d^2$, so both are live. They are distinct since equality would make $3$ a rational square. Both points with ordinates $mr,mt$ are on $E_d$. This recovers exactly the points of the second curve with nonzero square abscissa. The other square classes on $E'_d$ are invisible to this particular lift.

## Counting the classes

For a curve $Y^2=X(X^2+aX+b)$, take the class of $X$ modulo nonzero rational squares. Use class $1$ at infinity and $b$ at $(0,0)$. Denote the image by $I$. The corresponding coefficients on the second curve are $-2a,a^2-4b$. In this case these are $6d,-3d^2$, just as the chord calculation gives. Tate's formula states
$$
2^{\operatorname{rank} E_d(\mathbf Q)+2}=|I_d|\,|I'_d|.
$$

Here is the elementary test used for the two small parameters. For $X\ne0$, every prime outside $b$ has even valuation in $X$. A positive valuation leaves $X^2+aX+b$ a unit, and a negative valuation gives valuation $3\operatorname{ord}_p(X)$ on the right of the equation. Hence the class has a signed squarefree representative $b_1$ dividing $b$. Write $X=b_1 M^2/Z^2$ with coprime integers $M,Z$ and $Z>0$. Substitution shows that
$$
N^2=b_1 M^4+aM^2Z^2+(b/b_1) Z^4
$$
for an integer $N$, since the expression is an integer and the square of the rational number $YZ^3/(b_1M)$. The images are subgroups, so multiplying classes by the class of $(0,0)$ preserves each image.

### Original distance

For $d=1,2$, the quadratic $r^2-3dr+3d^2$ is positive for every rational $r$. Only positive classes arise. In both cases $1,3$ occur at infinity and the anchor. For $d=1$ these exhaust the candidates. For $d=2$ the additional candidates $2,6$ occur together or are both absent. The test for $2$ is
$$
N^2=2M^4-6M^2 Z^2+6Z^4.
$$
Modulo eight the right side is $2$ if $M$ is odd and $6$ otherwise, since at least one input is odd. Neither is a square. Thus $I_1=I_2=\{1,3\}$.

### Second cubic

For $d=1,2$ the two automatic classes are $1,-3$. At $d=1$ the only other pair is $-1,3$. At $d=2$ the three other pairs are $(-1,3),(2,-6),(-2,6)$.

For $b_1=-1$ or $2$ when present, reduction modulo three gives $N^2\equiv -M^4$. Thus $3$ divides both $M$ and $N$. Reducing modulo nine now forces $3\mid Z$, since $b/b_1$ contains exactly one factor of three. This contradicts coprimality. At $d=2$ the remaining pair really occurs. Substituting $V=-2$ gives $B^2=64$, so $(-2,8)$ supplies class $-2$. It has no rational chord lift.

| Parameter | $I_d$ | $I'_d$ | Rank by Tate's formula | Central order |
| --- | --- | --- | ---: | ---: |
| 1 | $1,3$ | $1,-3$ | 0 | [0](ORDER.md) |
| 2 | $1,3$ | $1,-3,-2,6$ | 1 | [1](../bsd-product/ORDER.md) |

The extra pair doubles the image size and accounts for precisely one rank increment. This is an explanation of two examples. Neither two-isogeny descent nor the analytic order arguments have been formalized in Lean here. In particular these computations do not identify a global order for arbitrary $d$.
