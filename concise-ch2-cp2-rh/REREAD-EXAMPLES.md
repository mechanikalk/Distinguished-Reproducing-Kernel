# What changes when a return test is omitted?

Each example below passes six of the [seven tests](REREAD.md) for the displayed reference and fails the remaining one. None is a counterexample to the Lean equivalence. None assumes it represents the intended physical geometry.

| Missing test | Example | Witness |
|---|---|---|
| 1. Cell return | 9 points | The value $-e$ is read but never reproduced. |
| 2. Point return | 16 points | A live row has a blank diagonal. |
| 3. Reciprocal perpendicularity | 6 points | Row 5 misses direction 2, while row 2 meets direction 5. |
| 4. Order at the unit | Quaternionic plane | The two readings are $-k$ and $k$. |
| 5. Nontriviality | 6 points | All pairs of live rows have a common contact. |
| 6. Common reading | 10 points | The blank and the unit disagree in every live direction. |
| 7. Composition | 19 points | One order admits output 2 where the other excludes it. |

## How the finite checks work

The [Python tests](audit/test_reread_examples.py) work with exact finite sets outside Lean. They verify symmetry and distinct rows first. These facts make enumeration of paired relations feasible. If a point has two outputs under the first relation, test them against any column. The second relation is onto, so the two answers agree. Distinct rows force the same output. The same argument applies to the other slot. Both relations are therefore permutations. Membership in all directions restricts the first permutation. It determines the second because the image of each column is prescribed and all columns are distinct.

The program computes every possible reading and every pair of opposite outputs. It checks the point fixed point by recomputing directions on the returned table, including the case of an asymmetric intermediate table. It checks the [two orders of intersection reading](audit/test_live_inputs.py) directly. When cell return holds it also verifies that all paired changes have simultaneous square roots and that the equivalences for tests 3 and 4 hold in the example.

### Cell return

Take the ordinary dot product on $\mathbb F_3^2$ and let $Q$ hold when the value is $1$, with $e=(1,0)$. The reading of $(e,-e)$ is $-e$. Opposite outputs give only $0$ and $e$ when read against one another. This is the [common-unit example](WEAVE.md) with a genuine quarter-turn.

### Point return

Use the bilinear form $B(x,y)=x_1 y_1+x_2 y_2$ on $\mathbb F_4^2$, with $Q$ at value $1$ and $e=(1,0)$. The point $x=(1,1)$ is live yet $B(x,x)=0$. The cell $(0,x)$ is occupied in $P(Q)$ and unoccupied in $P(P(Q))$. All other tests pass.

### Reciprocal perpendicularity

Number the rows from zero. Set $e=1$ and use the occupied columns

$$
\varnothing,\quad \{1,2,3\},\quad \{1,2,4\},\quad \{1,3,5\},\quad \{2,5\},\quad \{3,4\}.
$$

The only paired change is the identity in both slots. The reading returns 1 at contacts and 0 elsewhere. Yet $A_2=\{0,2\}$ and $A_5=\{0,4,5\}$. Row 5 misses $A_2$, but row 2 meets $A_5$ at 4. Thus the returned values at $(5,2)$ and $(5,0)$ agree although rows 2 and 0 disagree on $A_5$.

### Nontriviality

Again set $e=1$. Use the occupied columns

$$
\varnothing,\quad \{1,2,3\},\quad \{1,2,3,4\},\quad \{1,2,3,5\},\quad \{2,4,5\},\quad \{3,4,5\}.
$$

Every live row intersects every other live row. The calculation still passes the point and cell return tests and the two composition orders.

### Common reading

Use one blank and the nine pairs $(i,u)$ modulo three. Put a contact between $(i,u)$ and $(j,v)$ when $u+v+ij=0$ modulo three. The unit is $(0,0)$. Every live direction contains a point contacting the unit. No such point contacts the blank.

### Composition

Use one blank and points $(i,u)$ with $0\le i<6$ and $u$ modulo three. The point number is $1+3i+u$. Put a contact between $(i,u)$ and $(j,v)$ when $M_{ij}$ exists and $u+v+M_{ij}=0$ modulo three, using

$$
M=\begin{pmatrix}
0&-&0&0&0&1\\
-&0&0&2&2&2\\
0&0&0&-&1&0\\
0&2&-&0&2&2\\
0&2&1&2&0&-\\
1&2&0&2&-&0
\end{pmatrix}.
$$

Take point numbers $e=k=1$, $f=4$, $d=7$. Write $C_j(a,b,z)$ for the intersection reading at $j$. Then $C_k(3,0,3)$ and $C_d(1,3,0)$ hold. So does $C_d(1,3,2)$, while $C_k(0,0,2)$ fails. This is a witness to failure of the biconditional in test 7.

## Order at the unit

This is an argument with the ordinary quaternions, outside the Lean development. The Python test verifies the two signed products at the end. The infinite example uses the [quaternionic geometry](EXACT-EXAMPLE.md) with

$$
B(x,y)=x_1\bar y_1+x_2\bar y_2,\quad Q(x,y)\iff B(x,y)=1,\quad e=(1,0).
$$

For a live $k$, $A_k$ is its left line and agreement is equality of $B(-,k)$. Positivity of $B(k,k)$ gives point recognition and hence point return. Orthogonality is reciprocal. The rows of $e$ and $2e$ are disjoint. Any two points agree along a live vector perpendicular to their difference. The two orders of intersection reading reduce to adding the two contributions, including when the second contribution can only be zero.

Every paired change acts by $x\mapsto\lambda x$ and $y\mapsto\bar\lambda^{-1}y$ for a common nonzero quaternion $\lambda$. Indeed, both slots preserve lines. At a contact the two factors must satisfy $\lambda_x\bar\mu_y=1$. Two independent inputs share a contact, and inputs on one line can both be compared with a point off that line. Thus the first factor is constant and the second is determined. The blank is fixed. Conversely each such pair preserves and reflects contacts.

Testing all $\lambda$ shows that the reading of $(x,y)$ is the scalar $B(y,x)$ on the reference line. In fact $\lambda B(x,y)=1$ and $\lambda\bar a=1$ have the same solutions exactly when $a=B(y,x)$. A nonzero answer has a detecting test. To return value $a$, choose a quaternion $u$ with $u^2=a$. Such roots exist in the complex plane spanned by 1 and the imaginary direction of $a$, using any imaginary unit for a real $a$. Reading $(e,u)$ and $(u,e)$ gives $u,\bar u$, whose reversed reading is $u^2$. Value 1 returns precisely the contact. This verifies test 1.

Finally read $i$ and $j$ against $e$. Their answers are $-i$ and $-j$. The two readings in test 4 are

$$
R(i,-j)=(-j)(-i)=-k,\qquad R(j,-i)=(-i)(-j)=k.
$$

Here $R$ denotes the unique answer. Paired changes can preserve the unit while conjugating other values.
