# Why returning individual entries can miss a row

The [weaker input to `polar_criterion`](../polarization/RHPolarSelection.lean#L95) consists of one contact, a projection equality and an entry-by-entry return equality. In the two-stage intuitionistic interpretation below all three hold, but the initial stage does not force

$$
\forall x,\quad (\exists t,\ Q(x,t))\ \lor\ \neg(\exists t,\ Q(x,t)).
$$

The obstruction is a point on a unit axis whose reciprocal becomes available only at the second stage.

## Two stages

Put
$$
R=\bigcup_{j\ge0}\mathbb R((\epsilon^{1/2^j})),\qquad F=R[i],\qquad i^2=-1.
$$
Each Laurent series has exponents bounded below on one dyadic grid. Pass to a common grid to add or multiply. A nonzero series has an inverse by factoring out its leading monomial and using the geometric series on the positive-order remainder. Order \(R\) by the sign of the leading coefficient. Every positive series has a square root. Halve the leading exponent, take the positive square root of the leading coefficient, then solve each subsequent coefficient in order by dividing by twice that first root coefficient. In particular \(\epsilon\) is positive and smaller than every positive real constant.

Write \(\bar z\) for conjugation and \(|z|=\sqrt{z\bar z}\). For \(z=a+ib\) with \(b\ne0\), a square root is \(u+i b/(2u)\) where \(u=\sqrt{(|z|+a)/2}\). For \(b=0\) take a real or purely imaginary root according to the sign of \(a\).

Let \(O\) be the subring of elements bounded in modulus by some real constant, equivalently with no negative exponents in either component. A square root of a unit of \(O\) is a unit of \(O\), since the squared moduli of the root and its inverse are both bounded. Use the inclusion
$$
X_0=O^2\ \longrightarrow\ X_1=F^2,
\qquad Q(x,y)\ \Longleftrightarrow\
\langle x,y\rangle=x_1\bar y_1+x_2\bar y_2=1
$$
at both stages. In particular \(Q\) is symmetric and \(e_1=(1,0)\) contacts itself.

Existence needs a witness at the current stage. A disjunction needs a forced alternative there. Implications and universal quantifiers are tested now and at every later stage, so negation requires failure at every accessible stage. Predicates quantified at stage 0 range over **all** pairs of relations whose positive entries persist to stage 1. At stage 1 they range over all relations there. Only \(Q\) has been specified in advance.

## Directions and projections

Use the [directions and agreements](../Directions.lean#L8) and the [projection and table operations](../profiles/RHViews.lean#L10). The direction \(A_k\) consists of the points whose whole row agrees with \(k\)'s or whose row shares no contact with \(k\)'s. Directional agreement \(x\equiv_k y\) tests the two rows on \(A_k\) alone. At either stage whole-row equality for \(Q\) is point equality, and the only blank is \(0\). Indeed at stage 1 any nonzero vector has a contact, independent rows can be separated by solving two linear equations, and distinct nonzero proportional vectors cannot share a contact. Stage 0 row equality must persist there.

For nonzero \(k\), the direction \(A_k\) consists of the current points on \(Fk\). Independent rows share a contact at stage 1 by solving two equations with right sides \(1,1\), so their sharing cannot be negated at stage 0. Distinct proportional rows have no shared contact at either stage. Also \(A_0\) is the entire domain. For \(k\ne0\),
$$
x\equiv_k y\quad\Longleftrightarrow\quad
\langle x,k\rangle=\langle y,k\rangle .
$$
Equal values give the same answers on the line. Unequal values are separated by rescaling \(k\) at stage 1 so one nonzero value gives a contact.

Two ordered pairs are linked if every persistent predicate invariant under simultaneous projection agrees on them. A generating projection in `ActiveLink` takes \(r,s\) to \(a,b\) on a unit axis \(Fe\). It requires a probe \(f\) having a contact but none on \(A_e\), a probe \(p\) for which silence on \(A_e\) is negated, and the three agreements \(r\equiv_f s,\ r\equiv_p a,\ s\equiv_p b\). The first probe \(f\) is perpendicular to \(e\), so \(r\equiv_f s\) puts \(r-s\) on \(Fe\). The active probe \(p\) has \(\langle e,p\rangle\ne0\), because activity is the negation of silence on \(A_e\). Thus \(r\equiv_p a\) and \(s\equiv_p b\) give \(r-s=a-b\). Testing the persistent predicate “the difference equals this fixed vector” shows that every link preserves difference.

Conversely, link any \((x,k)\) to \((d,0)\) where \(d=x-k\). Choose \(e=d/\sqrt{\langle d,d\rangle}\) if \(d\ne0\), and \(e=e_1\) otherwise. Choose a perpendicular unit \(f\). All unit vectors have bounded components.

* If \(k\notin Fe\), take a unit probe \(p\perp k\). It is active on \(A_e\) since a contact exists there at stage 1. The pair projects directly to \((d,0)\).
* If \(k\in Fe\), the pair \((x+f,k+f)\) projects to \((x,k)\) with probe \(e\) and to \((d,0)\) by the first case.

The auxiliary points are available at the current stage. Every invariant predicate agrees along these projections in either order. Thus writing \(\simeq\) for `ActiveLink` gives exactly the first equality
$$
Q(k,t)\ \longleftrightarrow\ \exists o,d,z,\quad
o\text{ blank},\quad (x,k)\simeq(d,o)\simeq(x,z),\quad Q(t,z).
$$
Use \(o=0,d=x-k,z=k\) forward. In reverse the equal differences force \(z=k\).

## All admissible comparison tables

`SameViews` means equality of the collections of whole rows visible in each direction, and likewise for columns by transposition. Each relation computes its own directions. A row predicate is visible in direction \(k\) if some point of \(A_k\) realizes it, with the match persisting at all accessible stages.

At stage 1, suppose `SameViews` holds between \(Q\) and \(S\). Every \(S\)-row at \(x\) is visible in its own direction, so it is a \(Q\)-row at a unique \(f(x)\in A_x^Q\). Conversely every \(Q\)-row occurs, so \(f\) is onto. For \(x\ne0\), if \(f(x)=0\) then the blank \(S\)-row makes \(A_x^S\) the whole plane. This would put the range of \(f\) in \(Fx\), a contradiction. Hence \(f(0)=0\) by surjectivity and \(f(x)=\lambda_x x\) for \(x\ne0\). Applying the same argument to columns gives \(g(y)=\mu_y y\) for \(y\ne0\).

For independent \(x,x'\), solve
\(\langle x,y\rangle=1/\lambda_x\) and \(\langle x',y\rangle=1/\lambda_{x'}\).
Both \(S\)-entries hold. Comparing with \(Q(x,g(y))\) and \(Q(x',g(y))\) gives \(\lambda_x=\bar\mu_y=\lambda_{x'}\). A third direction independent of each connects proportional vectors. Thus \(S=S_\lambda\), where
$$
S_\lambda(x,y)\ \Longleftrightarrow\ Q(\lambda x,y),\qquad \lambda\ne0.
$$

If `SameViews` holds at stage 0, the same argument at stage 1 fixes \(\lambda\). Each stage 0 row of \(S\) already has a representative in \(O^2\) whose equality of rows persists. Uniqueness at stage 1 forces that representative to be \(\lambda x\). Likewise every stage 0 \(Q\)-row already occurs. Applying both facts at \(e_1\) gives \(\lambda,\lambda^{-1}\in O\). The whole stage 0 relation is therefore the restriction of \(S_\lambda\).

Conversely every such unit gives `SameViews`. The directions of \(S_\lambda\) and its transpose are the same as those of \(Q\), by the shared-contact calculation above. On each direction the row and column changes \(x\mapsto\lambda x\), \(y\mapsto\bar\lambda y\) are bijections at both stages. They transport witnesses for every persistent row or column predicate.

## Entry return and the missing witness

Write \(\star\) for `ReadThrough` with reference \(Q\). It looks up the first table's row in \(Q\) and queries the second table at the matching point. The unique row match gives \(S_\mu\star S_\lambda=S_{\lambda\mu}\). Let \(Q(e,e)\), \(x=\alpha e\) and \(S=S_\lambda\). Here \(\alpha=\langle x,e\rangle\) lies in the current ring. The second equality is
$$
S(x,a)\ \longleftrightarrow\ \exists T,b,\quad
\operatorname{SameViews}(Q,T),\quad Q(x,b),\quad
(T\star T)(e,b),\quad (T\star(S\star T))(e,a).
$$
If \(S(x,a)\), then \(\lambda\alpha\langle e,a\rangle=1\), making \(\alpha\) a unit. Take \(\mu^2=\alpha,\ T=S_\mu,\ b=e/\bar\alpha\). All witnesses belong to the current stage. Conversely write \(T=S_\mu\). The two hits at \(b\) force \(\alpha=\mu^2\), and the last hit gives \(S(x,a)\).

Now let \(x=\epsilon e_1\). A contact requires \(t_1=\epsilon^{-1}\), impossible at stage 0 and available at stage 1. Thus stage 0 forces double negation of contact existence but neither alternative of the row disjunction. This also explains why the [stronger uniform return](../polarization/RHPolarLocal.lean#L19) fails there. Use the uniform test with \(S=Q\) and \(e=e_1\). A table forced empty would still be empty at stage 1, missing the hit at \(\epsilon^{-1}e_1\). A comparison table \(T=S_\mu\) at stage 0 would produce an immediate hit at \(e_1/\bar\mu^2\) via \(T\star(Q\star T)\), even though \(x\) has none.

This is an external countermodel for the displayed formulas in varying-domain intuitionistic higher-order semantics. It leaves the stronger selection theorem and its constructed example intact. No soundness theorem for the entire Lean kernel in this semantics or independence theorem about Lean is claimed.
