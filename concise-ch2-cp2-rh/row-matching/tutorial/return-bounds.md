# How large is the next square?

This is the mathematical appendix to [Can a new question change an old answer?](return-persistence.md).

Take the fixed square on E, O, F, J. Its yes sets in that order are {E,J}, {}, {F,J}, {E,F}. Keep O blank and preserve all old cells. Call the old set B. We ask for the smallest total size m of a finite symmetric candidate satisfying both conditions below.

1. The [first return](../../polarization/RHPolarSelection.lean#L47) is correct for all 64 choices of start x, row k and column t in B. Witnesses, directions and links use the whole candidate.
2. The [second return](../../polarization/RHPolarSelection.lean#L49) holds everywhere on that same candidate.

The choice of B as the range of the first three universal variables is part of the experiment. Under these conditions the present bound is

$$10\ \leq\ m\ \leq\ 256.$$

No assumption that the candidate embeds in a full solution is made. The two examples at the upper bound fail the first return on new inputs. The full datum rules out every finite size by [thermal_return](../../thermodynamics/ThermalReturn.lean#L20).

## Lower bound by finite search

[The C++ enumeration](source/extension_bound.cpp) checks only the first condition. Every new name has four freely chosen bits against E, F, J and itself. Its answer to O must be no. Sort the new names by those four bits, then try every symmetric choice of edges between different new names. Sorting loses no candidates since the old names stay fixed. Ties can cause repetitions. With r new names the number of cases checked is

$$\binom{15+r}{r}2^{r(r-1)/2}.$$

| Total size | Cases checked after sorting | Pass the first condition |
|---:|---:|---:|
| 4 | 1 | 0 |
| 5 | 16 | 0 |
| 6 | 272 | 0 |
| 7 | 6,528 | 0 |
| 8 | 248,064 | 0 |
| 9 | 15,876,096 | 0 |

The code joins pairs connected by a permitted simultaneous projection. This computes [ActiveLink](../../profiles/RHViews.lean#L21) because each invariant is constant on connected components and membership in a component is itself invariant. For each old (x,k), its component must contain a pair ending in a blank. For k equal to O this is immediate. Every other old k has an old yes requiring such a pair.

Once that condition holds, all old yes entries in row k return by choosing z equal to k and using symmetry. A false yes occurs exactly if some (x,z) in the component has an old yes in row z absent from row k. In particular, joining (E,E) and (E,O) is immediately fatal. These are the two rejection tests in the program. Neither distinct rows nor uniqueness of a blank name is required.

## Upper bound by construction

We now give two finite examples. The coordinates are tools for building explicit tables. The search for the lower bound used none of them.

Let $K$ consist of four-bit polynomials over the two-element field, with multiplication reduced modulo $a^4+a+1$. Use the conjugation $c^*=c^4$. The [finite certificate](source/finite_witnesses.py) checks that multiplication by every nonzero element permutes K, that conjugation is involutive and that squaring permutes K. Take all 256 pairs in $K^2$ and put

$$h(u,v)=u_1v_1^*+u_2v_2^*,\qquad Q(u,v)\iff h(u,v)=1.$$

Write $E=(1,0)$ and $O=(0,0)$. The two choices of old names are

| Choice | F | J | Q(E+F,E+F) |
|---|---|---|---|
| A | $(a,a^2)$ | $(1,a^2+1)$ | Yes |
| B | $(a^3+a+1,a^2)$ | $(1,a^3+a^2+1)$ | No |

Both restrictions give the original square. The table is symmetric. Its rows are distinct. The direction of a nonzero k is exactly the set of its scalar multiples. Two rows agree in that direction exactly when they have the same value against k. In fact, if the value is zero, there is no yes on the direction. Otherwise exactly one multiple gives a yes and determines the value. The certificate recomputes the directions and readings from the table.

### Why all old first returns hold

Every allowed projection from (r,s) to (u,v) preserves the difference $r-s$. Indeed, agreement in the silent direction f gives $h(r-s,f)=0$. The reference e is also orthogonal to f, so $r-s$ lies on the line of e. The output difference $u-v$ lies there too. The active reader k satisfies $h(e,k)\ne 0$ and reads the same value on both differences. This determines a unique element on that line. Consequently each link preserves differences. A return path through a blank from $(x,k)$ to $(x,z)$ must have $z=k$, excluding every false yes.

For every one of the sixteen old ordered pairs $(r,s)$ the certificate explicitly verifies one or two legal projection edges connecting it to $(r-s,O)$. These paths can be followed back, giving the positive returns. In this field subtraction equals addition.

For completeness, take a nonzero w with $h(w,w)=0$, for example $(1,1)$. It has a yes at E. Its difference from O lies on no line of a self-yes reference. Neither endpoint of an allowed projection can have this difference, by the same orthogonality argument. Thus $(O,w)$ is isolated and $Q(w,E)$ fails to return starting at O. This explains why the construction stops short of full reproduction.

### Why the second return holds everywhere

Consider any table S with the [same views](../../profiles/RHViews.lean#L15) as Q. Its row at nonzero x is the Q row at some $\lambda_x x$, since x belongs to its own direction. On each such direction all 16 different rows must occur among 16 names, so this assignment is a permutation there. The row assigned to O lies in every direction and must be the blank. Hence $\lambda_x$ is nonzero for nonzero x. The column argument gives a nonzero factor $\mu_y$ for each nonzero y.

Take independent x and z. Choose y with $h(x,y)=h(z,y)=1/\lambda_x$, possible since the two equations are independent. Row x gives a yes at y, so the column description gives $\mu_y^*=\lambda_x$. That column therefore gives a yes at z, implying $\lambda_z=\lambda_x$. For two collinear nonzero inputs, use a third vector independent of each. All row factors are thus one scalar $\sigma$. Conversely each nonzero scalar gives a same-view table by permuting rows on each line and columns by the conjugate factor.

For any self-yes reference e, take $x=\kappa e$. If x is nonzero, choose $\gamma^2=\kappa$. This is possible since squaring permutes K. Use the table T with row factor $\gamma$. Reading through the table with factor $\sigma$ and using T on both sides gives row factor $\gamma\sigma\gamma=\kappa\sigma$. At e this is precisely the row of S at x. The same T works for every S. For x equal to O, the empty T gives the required blank reading. This proves the second condition.

Finally, the unique U linked by $(E,F)\sim(U,O)$ equals $E-F$ by preservation of differences and existence of the verified path. Its self-answer differs between the two choices. A renaming fixing all four old names must preserve that answer. Hence the examples are inequivalent as extensions, although both use the same unmarked table. This does not establish nonuniqueness at the minimum.

### Reproduction commands

Run in the tutorial directory. The construction checker verifies the finite arithmetic, the old cells, the direction tests and the stated projection paths. Exclusion of false positives and classification of all same-view tables use the arguments above. These experiments have not been formalized as new Lean theorems.

```sh
c++ -O3 -std=c++17 source/extension_bound.cpp -o .build/extension_bound
.build/extension_bound
python3 -B source/finite_witnesses.py
```
