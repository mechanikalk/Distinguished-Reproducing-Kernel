# What happens if we read down instead?

*Continue from [What is half a flip?](quarter-turn.md). Keep E, W, F and −W in that order. They stand for 1, i, −1 and −i. A filled dot means yes. The tables on screen show only the named rows and columns. Equalities between names mean equality of their complete rows.*

## 1. Two questions about the same move

*Show the four names on a circle. Keep just the arrows entering and leaving E.*

What comes **after** E?

W. That’s the point we called i.

What comes **before** E?

Minus W.

We can get both answers by looking at exactly the same table. All we have to change is the direction we read it.

*Place the turn table T beside the original Q. Underline the E row of T.*

| T | E | W | F | −W |
|---|:-:|:-:|:-:|:-:|
| E | ○ | ● | ○ | ○ |
| W | ○ | ○ | ● | ○ |
| F | ○ | ○ | ○ | ● |
| −W | ● | ○ | ○ | ○ |

| Q | E | W | F | −W |
|---|:-:|:-:|:-:|:-:|
| E | ● | ○ | ○ | ○ |
| W | ○ | ● | ○ | ○ |
| F | ○ | ○ | ● | ○ |
| −W | ○ | ○ | ○ | ● |

Remember how we made T. Each point borrows the row of the point one turn ahead. So E borrows W’s row. There’s its yes, under W.

*Move the highlight to column E of T. Pause before highlighting the match in Q.*

Now read down. Who borrowed E’s row?

The point one step behind E. Minus W. And the column we see is the column named −W in Q.

## 2. Can a missing column spoil this?

*Keep the highlights. Let the tables extend beyond the visible square, as when we revealed J in the previous chapter.*

Last time, a single question outside the picture changed everything. How do we know these matches hold all the way down?

Here’s the property of our turn that matters. Turn **both** points together and every contact stays the same. Every yes stays yes. Every no stays no.

*Use H for the motion and T for the table. Start with the pair (x, −W). Turn both points one step forward. The second point lands on E.*

$$
Q(x,-W)\ \longleftrightarrow\ Q(Hx,E)\ \longleftrightarrow\ T(x,E).
$$

We could put absolutely any row in place of x. That’s the entire column.

So we have a way to move the turn from one side of a question to the other. Turn the first point forward, or turn the second point backward. Either way we get the same answer.

## 3. Give the column match a name

*Write $z$ over the row match at E and $z^\ast$ over the column match at E. Keep the original Q visible.*

Suppose a table gives us the scalar z when we read across at E. Let’s call the scalar we get by reading down at E its **adjoint**, written $z^*$.

We can do that because an admissible table has to match complete columns too. Turning the table across its diagonal exchanges those two readings. Do it twice and we’re back where we started.

For our quarter-turn, we just found

$$
i^*=-i.
$$

Now there’s a tempting guess. If the column goes backward, does it always undo whatever the row does?

## 4. Try doubling

*Return to the old diameter. Mark A at one half, E at one, and B at two. Use D for the doubling table.*

Doubling sends E to B. So the row at E in D matches the row at B in Q.

Now read down column E in D. Which point doubles to E?

A. Put a dot there.

*Keep the dot at A. Cover the column names in Q and ask the viewer to find the column with that dot. Uncover B.*

Which **column** of Q has its yes at A?

B’s column. A and B have always said yes to each other.

So the dot is at one half, and the column is named two.

$$
2^*=2,\qquad i^*=-i.
$$

That’s enough to tell these two operations apart. Undoing a doubling would give us one half. Reading it down the column gives us two.

## 5. Watch a point reflect

*Return to the picture of a single direction. Mark 2+i by moving two steps along E and one along W. Take the column reading of each part.*

The table gives us another fact. Taking the adjoint of a sum gives the sum of the adjoints. We can read those two parts separately.

The two steps along E stay put. The step along W points the other way.

$$
(2+i)^*=2-i.
$$

*Draw a vertical segment from 2+i to 2−i. Its midpoint is 2.*

What’s the horizontal axis in this picture? It consists of the scalars whose row and column matches agree. Call them the real part of our scalar system.

Every scalar we recover has the form $a+ib$ with a and b on that fixed axis. The adjoint respects products as well as sums, so

$$
(a+ib)^*=a^*+i^*b^*=a-ib.
$$

*Reflect a few more points. Leave the original table in the corner and transpose it as each point reflects.*

This reflection is complex conjugation. We first saw it when we looked down a column.

## A deeper question for the presenter

### Did putting dots on the diagonal already assume the answer?

The four diagonal dots are a consequence of the previously recovered simultaneous turn. A permutation with period four by itself would give too little information. Here is how the return conditions rule out a turn that agrees with its transpose, without inserting a complex inner product.

1. The ordinary table answers yes or no. The full family of admissible tables supplies a finer reading $V(x,y)$. It is the scalar z for which every admissible R answers $R(y,x)$ exactly as it answers $R(E,z)$. Write $N(x)=V(x,x)$. A unit has reading 1. A point has reading zero on the diagonal exactly when its row is blank. A single no at $Q(x,x)$ is far weaker.
2. Moving the first argument of V by a scalar moves its value by that scalar. Moving the second argument uses its adjoint. Thus $N(W)=i\,i^*$ since $W=iE$. If $i^*=i$, this would give $N(W)=-1$.
3. Bring back the perpendicular unit G and form $U=W+G$. The mixed readings vanish since W lies in E’s direction. Thus $N(U)=N(W)+N(G)=-1+1=0$. Yet $V(U,G)=1$, so $Q(U,G)$ is yes. The supposedly blank row has a contact.
4. This rules out $i^*=i$. Taking the adjoint of $i^2=-1$ shows that $i^*$ is another square root of −1. Two roots of the same square agree or are opposite as rows. This leaves $-i$. This is a short explanation using the recovered arithmetic. The earlier Lean proof of the distinction uses just the diagonal and the mixed readings it has already constructed.

### Why the reflection covers every scalar

For any recovered z, transposing twice gives $(z^*)^*=z$. Take the midpoint $a=(z+z^*)/2$. It stays fixed. The displacement $z-a$ changes sign. Divide that displacement by i, which also changes sign. The quotient $b=(z-z^*)/(2i)$ stays fixed. Thus $z=a+ib$ and $z^*=a-ib$. This argument works internally. Identifying the fixed scalars with all of $\mathbb R$ would require a separate result.

### Lean references

- [The original hypotheses and scalar actions](../../polarization/RHPolarSelection.lean#L46) and [the full row and column requirement](../../profiles/RHViews.lean#L15) supply the setting. The [quarter-turn theorem](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-arithmetic/ReturnArithmeticNegation.lean#L340) gives simultaneous preservation. [The transpose stays admissible](../../polarization/RHPolarRead.lean#L25) and [the column at E characterizes the adjoint](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-arithmetic/ReturnArithmeticStar.lean#L100). The general transfer law is $Q(zx,y)\leftrightarrow Q(x,z^*y)$.
- [The diagonal criterion](../../polarization/RHPolarRead.lean#L85), [actions on the two arguments](../../polarization/RHPolarAction.lean#L32), [the perpendicular-unit contradiction](../../polarization/RHPolarCross.lean#L65) and [the distinction from the transpose](../../polarization/RHPolarAction.lean#L68) explain the sign. [The two-root result](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-order/ReturnOrderRoots.lean#L73) and [the adjoint of any turn](../../RHNorm.lean#L43) make it precise.
- [Additivity](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-arithmetic/ReturnArithmeticForm.lean#L70) follows by comparing the readings of $aE+bG$ and $E+G$ in the two orders. [Multiplicativity](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-arithmetic/ReturnArithmeticCubic.lean#L227), [reflection with whole coefficients](../../RHNorm.lean#L50) and [the split of every scalar](../../polar/RHPolarAngularParts.lean#L45) give the full formula.
