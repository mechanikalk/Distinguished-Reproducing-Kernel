# The negative unit tests the crossing

This is a paper argument about the [new return equation](../OPPOSED.md). The general real-plane example has not been formalized in Lean.

Put $Q(x,y)\iff x\cdot y=1$ on the real Euclidean plane. The origin is blank. For $k\ne0$, its positive columns form a line. Distinct rows in the same direction are disjoint and independent rows meet. So $A_k=\mathbb R k$ and $x\equiv_k y$ means $x\cdot k=y\cdot k$. This also proves the boxed point law. At $k=0$, the direction contains every point and agreement there compares the full rows.

## Links reproduce every contact

In a joint projection, $e$ is a unit vector. A live $f$ silent on its direction must be perpendicular to $e$. If $x\equiv_f y$ then $x-y$ is parallel to $e$. Projection with any $k$ satisfying $k\cdot e=1$ replaces $x,y$ by $(k\cdot x)e,(k\cdot y)e$. Their difference is still $x-y$. Consequently any two linked pairs have the same difference. For each fixed difference, being a pair with that difference is an invariant predicate in the [link definition](../recenter/RHRecenterLink.lean#L21).

Conversely, take a unit $e$ parallel to $x-y$ and a perpendicular unit $f$, with any $e$ when $x=y$. Write $a=e\cdot x$ and $b=e\cdot y$. Both $(x,y)$ and $(ae+f,be+f)$ project to $(ae,be)$ using $k=e$. The second pair also projects to $((a-b)e,0)$ using $k=e-bf$. Thus $(x,y)$ links to $(x-y,0)$. With the start fixed, the difference determines the endpoint. Symmetry of the dot product gives the reversed contact.

## The crossing fails

Every paired change on this table has the form

$$
H(x)=s x,\qquad G(y)=y/s,\qquad s\ne0.
$$

Indeed, for a nonzero $x$, every $H$-image is a nonzero multiple of $x$ by direction preservation and a positive contact. Take independent $x,y$ and a common positive column $t$. Write the images of $x,y,t$ as $s x,r y,c t$ using $H,H,G$ respectively. Preservation gives $sc=rc=1$. Hence the two multipliers are equal for all choices of images. An intermediate independent row connects any two dependent nonzero rows. Every live column has a contact, so its multiplier must be reciprocal. Only the origin belongs to every direction.

Now set $z=e$ and $x=-e$. The reading is active because $Q(-e,-e)$ holds and $-e\in A_e$. With the identity relabelling, the forward and backward inputs become $se,-se$. Their contact would require

$$
-s^2=1 .
$$

No real $s$ works. In the return equation one can take $k=t=e$ and probe $x=-e$. Equality of differences forces the returned row $z=e$, so varying the endpoint cannot help.

## Why the two possible signs have the same effect

For the Hermitian convention linear in the first input, consider the explicit scalar pairs $H_s(x)=s x$ and $G_s(y)=y/\bar s$ for $s\ne0$. Applying the first forward and the partner backwards multiplies the Hermitian value by $s^2$. For the negative reading both $s=i$ and $s=-i$ return one. Their second applications both send every point to its negative.

The [finite arithmetic check](test_opposed.py) uses rational pairs for these two signs and 48 nonzero Gaussian integer relabellings. It illustrates scalar changes only. The [Lean uniqueness theorem](RHOpposed.lean#L459) applies to every successful pair under the formal return equation and requires no external scalar field.
