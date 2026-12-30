# One selected equation in both charts

The [selection theorem](RHShearClosure.lean#L25) starts with the unchanged `Concise.ContactInput.datum Q` in `base.zip`. At every admissible unit, the original observation test accepts exactly the pair obtained from the single equation

$$
a=(1+r)^3 b,\qquad r=\langle x,y\rangle .
$$

The forward reading puts $b=1$. The other reading reverses the first input and puts $a=1$. This gives $K_+=(1+r)^3$ and $(1-r)^3 K_-=1$ away from $r=1$. The formal relation gives the blank at the pole. The [unit theorem](RHShearUnits.lean#L25) fixes the scale on each face and forces both exponents to represent $1+1+1$. Units form one orbit. Changing the unit can change the named entries.

The [joint theorem](gauge/RHGaugeClosure.lean#L64) takes that same datum as its only proof input. It gives a solution and records all the [conclusions](gauge/RHGaugeClosure.lean#L27) at a single unit and origin. Every candidate pair passes the original observation test exactly when both of its tables agree entry by entry with this pair. The [same proof on any solution](gauge/RHGaugeClosure.lean#L44) with distinct scalar names includes the signed cubic covariance, tangent space, metric, connection, curvature and moments. These geometric results come after selection. The earlier [proof of the exponent](SHEAR.md) uses no moment or Hamiltonian convention.

## How the phase is forced

Use $\varepsilon=+1$ on the compact chart and $\varepsilon=-1$ on the ball. Write $D_x=1+\varepsilon\langle x,x\rangle>0$. At the base line the [tangent calculation](gauge/RHGaugeHom.lean#L62) sends a velocity $u$ to the linear map $a\mapsto au$ from the line to its complement. Varying the representative adds only a line component. The [two coordinates](gauge/RHGaugeHomReturn.lean#L18) and [stabilizer action](gauge/RHGaugeHomAction.lean#L59) work on both faces.

Suppose a transformation preserving the signed form sends $(1,x)$ to $j(1,y)$ with $j\ne 0$. The [normalized lift](gauge/RHGaugeLift.lean#L44) uses the positive diagonal root. The [linear coefficient](gauge/RHGaugeStep.lean#L24) uses the actual image of the velocity. In these coordinates

$$
n_x=\frac{(1,x)}{\sqrt{D_x}},\quad
R n_x=p\,n_y,\quad p=\frac{j}{|j|},\qquad
R(0,u)=k(1,y)+j(0,v).
$$

To measure the rate of $p$, write $j=rp$ with $r>0$. Expand both $j=rp$ and $pp^*=1$ to first order. The [defining equations](gauge/RHGaugeJet.lean#L27) for $\dot r,\dot p$ are

$$
k=\dot r\,p+r\dot p,\qquad \dot r^*=\dot r,\qquad
\dot p\,p^*+p\,\dot p^*=0.
$$

The [rate theorem](gauge/RHGaugeRate.lean#L22) proves that $t=p^{-1}\dot p$ exists with
$2t=k/j-(k/j)^*$. The [uniqueness proof](gauge/RHGaugeRate.lean#L55) fixes its scalar name. Comparing two [orthogonal decompositions](gauge/RHGaugeTransfer.lean#L22) of $R(0,u)$ now gives the [connection law](gauge/RHGaugeRate.lean#L67)

$$
\alpha_y(v)=\alpha_x(u)-t .
$$

For a second transported velocity $a\mapsto b$, the [joint chart law](gauge/RHGaugeLaws.lean#L47) gives $g_y(v,b)=g_x(u,a)$ and $F_y(v,b)=F_x(u,a)$ as equal scalar values. The joint theorem supplies transformations between any two points in the domain of each sign. This calculation concerns exact first coefficients over the recovered scalars.

## A sign in the Hamiltonian identity

For every total skew generator with values in the recovered carrier, [linearity](gauge/RHGaugeMomentLinear.lean#L91) follows by testing against every vector. For a nonisotropic vector $z$, the [trace calculation](gauge/RHGaugeMomentTrace.lean#L70) yields

$$
\mu_A([z])=i\,\frac{h_\varepsilon(Az,z)}{h_\varepsilon(z,z)}
          =i\,\operatorname{tr}(A P_z).
$$

For the [affine stabilizer](gauge/RHGaugeMomentAffine.lean#L59), the numerator is $i\varepsilon\langle A_E x,x\rangle$. Every recovered quarter turn $i$ gives a [central generator](gauge/RHGaugeMomentCentral.lean#L49) $-\varepsilon iI_E$. Its [radial moment](gauge/RHGaugeMomentRadial.lean#L68) is $\rho^2/(1+\varepsilon\rho^2)=S^2$ with $\rho^2=\langle x,x\rangle$ and $S=\rho/\sqrt{D_x}$. The comparison concerns the [internal polar coordinate](POLAR.md). An analytic identification with classical trigonometric functions remains separate.

Manuscript item 93 loses a factor in the normalization. In the manuscript convention $h_\varepsilon(n,n)=\varepsilon$, so $h_\varepsilon(An,n)=\varepsilon h_\varepsilon(Az,z)/h_\varepsilon(z,z)$. Lean uses a homogeneous form with positive leading entry on both faces. Multiplying a form by its sign leaves the quotient defining $\mu_A$ unchanged.

The [first coefficient of that quotient](gauge/RHGaugeHamiltonJet.lean#L30) and the [alternating metric pairing](polar/RHPolarConnectionOmega.lean#L21) are computed separately. For $X_A$ induced by the action of $A$, the [result](gauge/RHGaugeHamiltonIdentity.lean#L23) is

$$
d\mu_A(j)=\varepsilon\,\omega_\varepsilon(X_A,j).
$$

At the ball origin take $A(a,x)=(\langle x,e\rangle,ae)$ and $j=ie$. The [explicit witness](gauge/RHGaugeHamiltonBall.lean#L53) gives $\omega_-(X_A,j)=2$ and $d\mu_A(j)=-2$ with distinct rows. On the ball the unsigned formula holds [exactly at zero contraction](gauge/RHGaugeHamiltonIdentity.lean#L54). Keeping the sign in the differential identity preserves the printed moment and radial formulas.

## Verification and scope

The [reverse implication](gauge/RHGaugeClosure.lean#L72) retains the solution and the distinct axis. The [closed model](gauge/RHGaugeClosure.lean#L80) constructs an instance and reads the laws back. Membership records a proved proposition with its hypotheses intact. The formal input includes its original frame and motion conditions. The statements here concern that input.

The [inventory](verification/gauge/inventory.tsv) lists 88 further theorems and 24 definitions in 27 modules. The [replay](verification/gauge/totals.json) verified 14,814 declarations including 11,733 theorem statements in a fresh trust-zero Lean kernel with 89 additional generated recursors. The replayed proof dependencies include no axiom declarations or Mathlib. All earlier declarations and theorem inputs agree with the prior archive. The [argument list](verification/gauge/occurrences.tsv) records 39,268 proposition inputs across the tower. This counts occurrences of premises, including those in conditional lemmas.

The [comparison ledger](verification/gauge/claims.tsv) now maps 165 of 198 named historical assertions to internal work. The [five additional comparisons](scope/gauge.tsv) give four internal results and one correction. The other 33 assertions remain unmapped. A mapping alone gives no certification of the exact historical wording.

To check the saved evidence and regression tests without running Lean, use

~~~sh
python3 -B audit/check_gauge.py --inventory
python3 -B audit/test_gauge.py
~~~

A fresh replay uses `python3 -B audit/check_gauge.py` with the pinned Lean executable, one worker and the 9,536 MiB guard.
