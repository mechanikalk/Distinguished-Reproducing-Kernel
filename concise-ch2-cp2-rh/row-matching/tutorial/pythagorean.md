# Why do the squares add?

*Worked companion to [the revised script](squared-length.md#5-what-does-the-half-measure). The main script keeps one row fixed. This version also opens up both positions to show where the four readings come from. To revisit the original [film](length-film/The%20length%20of%20a%20yes.mp4), pause at 2:20.*

## First, which number is 0.5?

![The walk is 1 unit. The shortcut is about 0.707 units. The square on it has area 0.5 square units.](direct-length.svg)

The walk from O through A to C covers $0.5+0.5=1$ unit. The table measures C against itself. That gives **the squared direct length $OC^2=0.5$ square units**. The direct length is the side of that square, $OC=\sqrt{0.5}\approx0.707$ units.

The table gave us the 0.5 by matching a pair of entries. We still have to explain why that number equals the sum of the squares of the two legs.

## 1. Same two steps. Two different answers.

Take half a step to the right. Now take another half-step.

Which way?

*Play it twice. First go straight ahead to E. Then turn at A and go up to C. Leave both paths on screen.*

Each little step has squared length one quarter. So if we just add those quarters, we get a half.

Go straight ahead and we land at E, our unit. Its squared length is **one**.

Turn the corner and we land at C. The squared direct length is **0.5**.

The steps have exactly the same sizes in both pictures. **Where did the other half go when we turned the corner?**

## 2. Read the diagonal before we try to explain it

*Mark E one unit to the right and G one unit up. Put A halfway to E and Y halfway to G. Slide the arrow from O to Y over to A. Its tip lands on C.*

We’ll write that last move as $C=A+Y$. The second leg of the triangle is the step **from A to C**. Y is that same step drawn from the origin.

Let’s check all three measurements in the table. A filled dot means yes. Each line shows a different way of borrowing whole rows. In the doubling table, for example, the row at C comes from $2C$.

| Table | $(A,A)$ | $(Y,Y)$ | $(C,C)$ | $(E,P)$ | $(E,A)$ |
|---|:---:|:---:|:---:|:---:|:---:|
| Original | ○ | ○ | ○ | ○ | ○ |
| Double | ○ | ○ | ● | ○ | ● |
| Quadruple | ● | ● | ○ | ● | ○ |

Remember J, where the two tangents meet? Doubling C takes us to J. The original table says yes at $(J,C)$. That gives us the dot at $(C,C)$ in the middle line.

On that same line, the unit E says yes to A, the halfway point. On the last line it says yes to P, the quarter point.

*Pair each dot on the left with its dot on the right.*

Why is one match enough? Any other admissible table lighting up either member of a pair shares a yes with this table at the very same address. The return rules force those tables to agree everywhere. So the two entries always light up together.

$$
N(A)=\tfrac14,\qquad N(Y)=\tfrac14,\qquad N(C)=\tfrac12.
$$

We got all three numbers before adding anything. Now we have something to explain.

## 3. What can the horizontal direction see?

*Go back to the [very first table](klein-reconstruction.md#2-the-first-four-names). Bring back B, two units to the right. Add its vertical counterpart, $2G$.*

| Original table | O | A | Y | C |
|---|:---:|:---:|:---:|:---:|
| $B$ | ○ | ● | ○ | ● |
| $2G$ | ○ | ○ | ● | ● |

Cover the bottom row. Can you tell A and C apart?

Now cover the top row instead. Who looks like C this time?

Y.

Here’s what it means for our two directions to be perpendicular. G says no to **every** point on E’s axis. The return rules give us such a unit G. They also let us carry that silence along both axes.

Imagine we found a yes between a horizontal point and a vertical point. Because that vertical point has a yes, we can make G borrow its row. The yes would now sit in row G, in a horizontal column. But that column has to come from a horizontal column of the original table. We’d have found a horizontal point that G says yes to.

That contradicts how we chose G. So the whole vertical step Y looks like O to every horizontal test.

*Move O to A. Move Y by the very same amount. Watch Y land on C.*

The table’s rule for copying a step preserves agreement in each direction. If the horizontal tests couldn’t tell O from Y, they can’t tell A from C after that move. The same argument works vertically.

That’s why those two little rows captured something true of **all** the tests in their directions. Even if A borrows a different horizontal row, it still gives C and A the same answer.

## 4. One row is enough

Watch column A. Whatever admissible table we choose, it has to borrow an entire horizontal column. A and C agree on every such column. That proves $R(C,A)\longleftrightarrow R(A,A)$ for **every** admissible $R$. Likewise $R(C,Y)\longleftrightarrow R(Y,Y)$ in the vertical column. This step requires no symmetry of the borrowed table.

Let $M_K(x)$ be the reading at row K, column x. We find it by matching that cell to a column on the unit axis in row E across the full family of admissible tables. In Lean’s argument order, $M_K(x)=V(x,K)$.

| Fixed row | At A | At Y | At $A+Y$ |
|---|:---:|:---:|:---:|
| C | $M_A(A)=N(A)$ | $M_Y(Y)=N(Y)$ | $M_C(C)=N(C)$ |

The rule left to justify is $M_C(A+Y)=M_C(A)+M_C(Y)$. Here’s how the actual names from the picture do it.

*Mark D halfway along the diagonal from O to C. Then $D=J/4$. Keep P at $E/4$.*

| Quadrupling table | A | Y | D | P |
|---|:---:|:---:|:---:|:---:|
| Row C borrows $2J$ | ● | ● | ● | ○ |
| Row E borrows $4E$ | ○ | ○ | ● | ● |

We can check these dots from known contacts. In row C, move a doubling from $2J$ across to the other point. Twice A is E, twice Y is G, and twice D is C. J says yes to all three. In row E, $4E$ says yes to P and D since those two points agree on horizontal tests.

Follow the first three dots of row C. A and Y each match D. The shared-yes theorem promotes each match to an agreement across every admissible table. Testing a fixed row across the whole family is exactly testing its direction. So replacing a step by its match preserves agreement even when we add another step to both.

| Row | Make one replacement | Reason |
|---|---|---|
| C | $A+Y$ to $A+D$ | Y and D agree for C. |
| C | $A+D$ to $D+D$ | A and D agree for C. |
| Switch from C to E | Keep $D+D$ | It lies on J’s axis, where C and E agree. |
| E | $D+D$ to $D+P$ | D and P agree for E. |
| E | $D+P$ to $P+P$ | Replace the remaining D. |

The first entry is C against itself. The last is E against $P+P$. We have matched the squared direct length to the sum of the two quarter readings without adding any yes-or-no answers.

### Why the copies still exist when the legs change

Let $S=X+Y$, with X horizontal and Y vertical. For a nonblank Y, [a vertical test detects Y](../../pencil/RHPencilInterpolate.lean#L28). It also detects S. If S and E shared no yes, S would be horizontal, making that contact impossible. So we can use a shared test T in place of J. A blank Y gives the zero step.

Take one of the two recovered readings, p on E’s axis. How do we find its copy d on T’s axis?

1. For zero use the blank O. Otherwise [choose an admissible table H](../../pencil/RHPencilFamily.lean#L53) where E borrows p’s row.
2. Look at T in H. Its row comes from some d on T’s axis by [the same-views rule](../../profiles/RHViews.lean#L15).
3. In Q, rows E and T both say yes to E. They agree on E’s whole axis. In H, every column on E’s axis comes from that same axis, so those rows still agree there. This means p and d agree on E’s tests in Q.
4. Consequently p and d match in row E across all admissible tables. And d lies on T’s axis, where E and S agree. Hence d in row S has exactly the reading p.

Repeat for the other reading. The two copies needn’t be equal. [Their sum stays on the shared axis](../../polarization/RHPolarAxis.lean#L51) and the same five moves apply. In symbols,

$$
N(S)=M_S(X+Y)=M_S(X)+M_S(Y)=N(X)+N(Y).
$$

That proves Pythagoras. We can stop here, or look inside the calculation to see the two mixed readings separately.

## 5. One question becomes four

We can also unpack the same result by splitting both positions in the original question.

Write $V(x,y)$ for the reading of **column x in row y**. Just as in the film, we look along E’s axis for a point $z$ that gives the same answers in every admissible table.

$$
\underbrace{R(y,x)}_{\text{the question}}
\ \longleftrightarrow\
\underbrace{R(E,z)}_{\text{the match}}
\quad\text{for every admissible }R.
$$

That match gives $V(x,y)=z$. The special case $V(x,x)$ is our squared length $N(x)$. We can now write down exactly what those two directions told us.

$$
V(C,A)=V(A,A)=\tfrac14,\qquad
V(C,Y)=V(Y,Y)=\tfrac14.
$$

*Write C twice. Open up just the copy in the row position.*

$$
N(C)=V(C,A+Y)=V(C,A)+V(C,Y).
$$

There are our two quarters. But that last equals sign just did a lot of work. Why are we allowed to split the question?

Think of replacing each step by another step that looks the same to one fixed direction. Replace the second step first, then the first step.

$$
x+y\quad\longrightarrow\quad x+b\quad\longrightarrow\quad a+b.
$$

If $y$ looks like $b$, adding the same $x$ to both keeps them looking alike. If $x$ looks like $a$, adding the same $b$ to both keeps them looking alike too. So we can **add first and read once, or read each step and add the readings**.

There are two details to check. Each direction has its own tests, so we need to express both readings on the same scale. And we need the rule to work down columns as well as across rows. The proofs below show how to move to E’s scale, then transpose both comparisons, add and transpose back.

We’re adding the **values** recovered from the dots. Try adding the dots themselves. In the original table, E says no to A twice, yet E says yes to $A+A$.

*Open the remaining C in each term. Put the four readings in a square. Read each column name first.*

| Row ↓  /  Column → | A | Y |
|---|:---:|:---:|
| **A** | $V(A,A)$ | $V(Y,A)$ |
| **Y** | $V(A,Y)$ | $V(Y,Y)$ |

The two diagonal entries are our quarters. What goes in the other two places?

## 6. Two zeros that mean something different

Every admissible table has to borrow a horizontal row at A. We just saw that every such row says no to Y. Flipping the table gives another admissible table, so the reverse question always gives no as well.

That is the answer pattern of zero.

$$
V(Y,A)=0,\qquad V(A,Y)=0.
$$

Wait. Didn’t we just prove that zero requires a blank row?

**On the diagonal.** $V(A,A)=0$ would make A blank. Here $V(Y,A)=0$ says that A’s direction can’t see Y. Both points have plenty of relationships. Look back at B and $2G$.

*Keep the diagonal still. Straighten the second step, then turn it upright again.*

![Two horizontal half-steps give four quarters. Turning the second step upright leaves two diagonal quarters and makes both mixed readings zero.](two-half-steps.svg)

Going straight, the second step is another copy of A. All four questions ask A about itself. Four quarters give one.

Turning the corner, we keep both quarters on the diagonal and lose exactly the two mixed quarters. That’s the missing half.

## 7. Pythagoras from the four readings

*Drag the two endpoints along their own axes. Let the steps have any sizes. Call them X and Y.*

Nothing about the two zero entries depended on going halfway. As long as the directions are perpendicular, the four readings give

$$
\begin{aligned}
N(X+Y)
&=V(X,X)+V(Y,X)+V(X,Y)+V(Y,Y)\\
&=N(X)+0+0+N(Y).
\end{aligned}
$$

In the ordinary picture, call the two leg lengths $a$ and $b$, and the length of the direct trip $c$. Then

$$
\boxed{c^2=a^2+b^2}.
$$

Try three steps across and four up. The four entries are $9,0,0,16$. The table gives $25$ for the squared length of the direct trip. Its length is five.

*One last move. Take the second half-step straight back to O. Leave the two diagonal quarters visible.*

The total is now zero. Can you predict what the other two entries have to be?

Each is **minus one quarter**. Hold the first A fixed and add the two steps on the other side.

$$
\tfrac14 + V(A,-A)=V(A,A-A)=V(A,O)=0.
$$

Hold A fixed on the other side and we get the same answer for $V(-A,A)$. This time the two steps cancel. At a right angle the mixed entries themselves vanish.

## A closer look at that equals sign

*For a longer cut, pause here before opening the four squares.*

Remember E and G both saying yes to J? Take any two rows K and E that answer yes to the same T. The first return implies that [the rows agree on T’s whole axis](../../directional/RHBareProjection.lean#L69). This agreement survives in every admissible table. Any column we borrow on that axis comes from that same axis.

So we have a place to compare two scales. Put a copy of each step on T’s axis that looks the same to K. Add the copies. By the two replacements above, K reads their sum just as it reads the original sum. On this axis E sees the very same thing as K. The copies also match the two separate readings on E’s scale, so E sees their sum as the sum of those readings.

What if K and E have no common yes? The proof uses an intermediate direction to make the comparison in two stages. A blank K is easier. Every reading is zero.

To switch sides, suppose we know two readings $a$ and $b$. Make a point D by taking a horizontal step H that reads $a$ against E and a vertical step U that reads $b$ against G. Now ask D about $E+G$.

Hold $E+G$ still. Split **D**, the side where we already know how to add.

$$
V(D,E+G)=V(H,E+G)+V(U,E+G)=a+b.
$$

Why the last equality? To every horizontal test, $E+G$ looks exactly like E. To every vertical test, it looks exactly like G. By the same reasoning, $V(D,E)=a$ and $V(D,G)=b$.

Now we have a second picture of the two readings and we already know its sum. Flip both pictures. The two matches survive because transposes are admissible. Apply the addition rule we already have to each picture. Flip back and the sums still match. This is how the proof gets the other side without assuming that conjugation respects addition.

## Mathematical checks for the presenter

- **Starting point.** Use the same [contact, positive entry and two returns](../../polarization/RHPolarSelection.lean#L46) as before. [Addition and value](../../polarization/RHPolarSelection.lean#L53) use a blank origin, the relation `ActiveLink` and matching across all admissible tables. [The local reduction](../../polarization/RHPolarLocal.lean#L19) supplies the hypotheses of [the value theorem](../../polarization/RHPolarReturn.lean#L18). Equal values mean equality of complete rows. A named point on the unit axis stands for its scalar.
- **Reading the example.** In the real slice of the illustrative complex model, $A=E/2$, $Y=G/2$, $P=E/4$, $B=2E$ and $J=E+G$. A displayed scale $s$ uses $R_s(x,y)=Q(sx,y)$. The [shared-yes theorem](../../pencil/RHPencilPin.lean#L92) explains why one simultaneous hit suffices. The three displayed tables alone cannot certify zero.
- **The right angle.** The table defines [direction and agreement](../../Directions.lean#L11). [A perpendicular unit exists](../../overlap/RHOverlapPolar.lean#L56). [Transport](../../pencil/RHPencilFamily.lean#L53) and [the axis argument](../../pencil/RHPencilAgreement.lean#L55) extend the initial silence. [Orthogonality](../../polarization/RHPolarPair.lean#L40), [transposition](../../polarization/RHPolarRead.lean#L25) and [the zero test](../../pencil/RHPencilValues.lean#L76) give both mixed zeros. E and G can still share a yes at J, since J lies on neither axis.
- **Why addition works.** [Translation preserves directional agreement](../../affine/RHAffineGroup.lean#L80). [Replacing one summand at a time](../../polarization/RHPolarAxis.lean#L26) preserves it too. [A fixed row across the family](../../polarization/RHPolarRead.lean#L36) reads exactly this agreement. The proof [uses a common test](../../polarization/RHPolarBridge.lean#L36) to compare readings on the same axis and [an intermediate direction](../../polarization/RHPolarBridge.lean#L65) when needed. This yields [addition in the first position](../../polarization/RHPolarBridge.lean#L96). [Representing two values and their sum together](../../polarization/RHPolarPair.lean#L52) lets Lean [transpose both comparisons and add](../../polarization/RHPolarPair.lean#L100). The [four-term calculation](../../polarization/RHPolarCross.lean#L52) is inside the proof of `polar_cross`. The displayed Pythagorean identity is a corollary of these lemmas.
- **Scope.** The common-test picture describes the calculation. At this stage in the constructive proof Lean only needs [double-negated existence of intermediate projections](../../polarization/RHPolarAxis.lean#L59) to establish [a stable comparison](../../polarization/RHPolarAxis.lean#L73). The algebraic conclusion concerns the squared norm recovered from the table. Ordinary positive lengths and the numerical examples use the familiar model. The disk picture uses straight displacements in the surrounding plane. Distances along hyperbolic geodesics obey a different rule.
