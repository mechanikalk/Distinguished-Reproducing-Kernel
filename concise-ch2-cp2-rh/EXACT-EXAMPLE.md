# What goes wrong if only contact returns?

This mathematical example uses ordinary quaternions outside the Lean development. It illustrates the [exact comparison test](exact/RHExactCell.lean#L22). We can check everything with products and conjugation.

Take pairs of quaternions with left scalar multiplication. Put
$$
B(x,y)=x_1\bar y_1+x_2\bar y_2,\qquad Q(x,y)\ \Longleftrightarrow\ B(x,y)=1.
$$
Take $e=(1,0)$. The origin is blank and $e$ contacts itself. The form satisfies
$$
B(\lambda x,\mu y)=\lambda B(x,y)\bar\mu.
$$

## The geometry

Two independent rows have a common contact. Solve the two linear equations in $\bar t_1,\bar t_2$ with right sides 1. To see this directly, assume $x_1\ne0$, interchanging the coordinates if necessary. Substitute $\bar t_1=x_1^{-1}(1-x_2\bar t_2)$ into the second equation. The coefficient $y_2-y_1 x_1^{-1}x_2$ is nonzero by independence, hence invertible. Distinct nonzero multiples of one row cannot have a common contact. Rescaling test vectors to make any nonzero value a contact separates different rows.

Consequently for live $k$, direction (4) is the left line through $k$. Agreement (5) is equality of $B(-,k)$, since testing $\mu k$ multiplies the value on the right by $\bar\mu$. Projection to the line is
$$
v=B(x,k)B(k,k)^{-1}k.
$$
Here $B(k,k)>0$ is real. Any two different rows $x,y$ agree precisely in the live directions satisfying $B(x-y,k)=0$. These are one direction. For example, if $x_1-y_1\ne0$, solve the homogeneous equation for $\bar k_1$ in terms of $\bar k_2$. After conjugating, $k_2$ is the free left factor. The blank reference tests the entire table and cannot equalize distinct rows.

The points silent on $e$ are the vertical line. For each $k$ contacting $e$, write $k=(1,z)$. With $a,b,c$ identified with first-axis values, a vertical input $(0,t)$ contributes $b=t\bar z$. The joint reading is $c=a+b$ whenever this $b$ is representable. At any joint point $d$ of $e$ and a live vertical $f$ every $b$ is representable. Thus the composition rule is valid by associativity of addition, also when $z=0$.

## The old return of contacts

A [path](incidence/RHIncidencePath.lean#L17) from a live $a$ with parameter $\lambda a$ for $\lambda\ne0$ acts by $x\mapsto\lambda x$. In each shared contact the new test on the old test's direction is forced to be $\bar\lambda^{-1}t$. This forces the next output on its input's direction to be scaled by $\lambda$. Conversely, an intermediate direction distinct from the two input lines gives the two shared contacts. Blank pairs with blank.

This scaling with the transported test preserves every contact in both directions. In fact $B(\lambda x,\bar\lambda^{-1}t)=\lambda B(x,t)\lambda^{-1}$, which takes the value 1 exactly when $B(x,t)=1$. It also gives the [old normalization witnesses](echo/RHEchoContact.lean#L21). For every returned live $v$ and every live $y$ on its line write $v=qy$. Choose $\lambda$ with $\lambda^2=q$. Then $a=\lambda y$ and $\lambda a=v$.

For completeness, every nonzero quaternion $q=r+w$, with $r$ real and $w$ purely imaginary, has such a root. When $w\ne0$, set $s=\sqrt{(|q|+r)/2}$ and take $s+w/(2s)$. Its square is $q$ since $w^2=-|w|^2$. For real $q$, take a real root for positive $q$ and $i\sqrt{-q}$ for negative $q$.

## A particular cell fails exact return

Return the contact $(e,e)$. A representative $v$ agreeing with $e$ there and reached by the comparison from $y=-e$ must equal $e$. Indeed the first step sends $-e$ to a point $a$ on the same line. The path has a live base $a$ and $v$ is on its line, so agreement forces $v=e$.

The multiplier satisfies $\lambda^2=-1$. It is a purely imaginary unit. Choose a perpendicular imaginary unit $\mu$, so $\mu\lambda=-\lambda\mu$. Consider the old test $e$. The identity probe requires the returned test to contact $\lambda e$. The probe multiplying by $\mu$ sends $-\mu e$ to $e$ and sends its image under the change to
$$
\mu\lambda(-\mu e)=-\lambda e.
$$
The same returned test would have to contact both $\lambda e$ and $-\lambda e$. This is impossible. Thus the failure occurs for every possible choice of the root.

This separates preservation of the value 1 from exact comparison of all readings. It explains why the [Lean proof of exchange](exact/RHExactOrder.lean#L59) uses the latter.
