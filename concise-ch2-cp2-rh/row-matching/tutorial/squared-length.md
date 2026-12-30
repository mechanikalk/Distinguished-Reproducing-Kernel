# The length of a yes

## From a table of relationships to Pythagoras

*Revised narration and visual directions. To pick up where the [original film](length-film/The%20length%20of%20a%20yes.mp4) introduces C at 2:20, [start at scene 5](#5-what-does-the-half-measure). The last spoken scene is scene 11. Italics are directions for the presenter.*

*Continue from [the row and column lesson](row-column-conjugation.md). Mark O at zero, P at one quarter, A at one half, E at one and B at two. E is our unit because Q(E,E) is yes. In the small windows we show, a filled dot means yes. A hollow ring means no.*

## 1. Two identical answers

Could you measure a length with nothing but yes and no?

*Show A halfway from the centre of the circle to the rim. Take away the circle and the ruler. Keep the table. Cover everything except the diagonal entries for A and O.*

Does A say yes to itself? No.

Does O say yes to itself? No.

So why did we give one of these points a size and the other one zero?

*Uncover column B. A lights up. O stays dark.*

A has a relationship with B. O has no relationships at all. Can we get that difference to show up on the diagonal itself?

## 2. Change which row we borrow

We already know a way to ask more questions. We can build other tables out of Q’s own rows and columns. We keep the ones that give us exactly the same complete rows and columns in each direction. We called those tables admissible.

*Leave one finger on row A and another on column A. Change the table behind them.*

First try doubling. A borrows E’s row. Does E say yes to A? No.

Double again. Now A borrows B’s row. Does B say yes to A?

Yes. That’s the very contact we uncovered a moment ago.

| Table | Row borrowed at A | Answer at (A,A) |
|---|---|---|
| Original | A | ○ |
| Double | E | ○ |
| Quadruple | B | ● |

We held the question still. We found a table that could answer yes.

## 3. How do we read a number off that yes?

*Keep the quadrupling table on screen. Slide down to row E.*

We want to describe every point using the same unit. So let’s ask where we see that very same yes in row E, along E’s direction.

E is borrowing the row of the point four units out. Which point answers yes to that one?

*Light up P.*

The point a quarter of the way out.

So we have two entries that light up together. One is A against itself. The other is E against P.

Would they keep agreeing if we switched to a different table?

Here we can use a remarkable consequence of the return rules. If two admissible tables share even one yes at the same address, they agree everywhere. So any table that lights up either of these two entries agrees with our quadrupling table and lights up both.

*Keep those two entries fixed and page through other tables. Let their dots switch on and off together.*

That gives us a definition. Find the point z on E’s axis for which the following two questions always agree.

$$
R(x,x)\ \longleftrightarrow\ R(E,z)
\qquad\text{for every admissible }R.
$$

Call that point $N(x)$. In our example $N(A)=P$. The table we used was quadrupling. The value we read was **one quarter**.

## 4. Where did the square come from?

*Write A as half of E in each position. Circle both halves.*

Look at how many times A occurs in the question. Twice.

Remember how we moved a transformation from one side to the other by taking its adjoint? Halving looks the same from the row side and the column side. So move the first half over to the second half.

$$
R\left(\tfrac12 E,\tfrac12 E\right)
\ \longleftrightarrow\
R\left(E,\tfrac12\left(\tfrac12 E\right)\right).
$$

There’s our quarter again. Each copy of A contributed one factor of a half.

In our picture, take a unit in any direction and move a fraction of the way along it. The same fraction occurs twice. A point at distance $s$ gives a diagonal reading of $s$ times $s$. That’s why the table gives us a **squared length**.

## 5. What does the half measure?

*Replace the scene beginning at 2:20. Mark O at the centre. Draw the two legs one at a time. Keep the shortcut hidden.*

Walk half a unit to the right, from O to A. Turn and walk half a unit up, from A to C. How far did you walk?

One whole unit.

*Draw a straight line from O to C. Let the viewer compare it with the walk around the corner. Label the straight line with a question mark.*

How long is the shortcut?

Let’s ask the table. We’ll leave both legs out of this calculation. All we need is C and our unit E.

*Bring back J, where the two tangents meet, and B, two units along the horizontal. Switch to the doubling table. Highlight the two cells together.*

| Question in the doubling table | Question in the original table | Answer |
|---|---|:---:|
| C against C | J against C, because $2C=J$ | ● |
| E against A | B against A, because $2E=B$ | ● |

The first dot marks the question we want to answer. The second tells us where to read the answer on our scale. Any table lighting up either dot shares a yes with the doubling table, so it lights up both.

Where is A on the scale? Halfway. A tells us which number matches the diagonal cell. The measurement belongs to the shortcut from O to C.

*Write the superscript 2 before revealing 0.5. Build a square on the shortcut. Put 0.5 inside the square. Pause.*

**The squared direct length from O to C is 0.5 square units.**

$$
OC^2=N(C)=0.5.
$$

How long is the side of that square? We need the positive number that gives 0.5 when multiplied by itself. That number is about 0.707.

*Put ≈ 0.707 beside the straight segment. Keep 0.5 inside the square. Trace the two legs again.*

![The walk around the corner is 1 unit. The shortcut is about 0.707 units. The square on the shortcut has area 0.5 square units.](direct-length.svg)

One unit around the corner. About 0.707 units straight across. **Zero point five is the square of the straight distance.**

## 6. Could we have predicted it from the two steps?

*Slide a copy of the vertical step back to O. Call its endpoint Y. We now have two steps from O, ending at A and Y. Putting them end to end gives $C=A+Y$.*

Remember how we copied an arrow using the table? It recognises the step from O to Y again in the step from A to C. That’s what the plus sign in $C=A+Y$ means. We can join two steps before we know how long the shortcut is.

We already measured the horizontal half-step. Its square was one quarter. Try the vertical half-step on its own.

*In the quadrupling table, show the three dots. G is the vertical unit. P is the quarter mark on our scale.*

| Question | Row borrowed | Answer |
|---|---|:---:|
| A against A | $4A=B$ | ● |
| Y against Y | $4Y=2G$ | ● |
| E against P | $4E$ | ● |

Both steps match the quarter mark. Set the three readings side by side.

| First step squared | Second step squared | Shortcut squared |
|:---:|:---:|:---:|
| $0.25$ | $0.25$ | $0.5$ |

It looks as if the first two numbers add to the third. Is that a rule?

*Straighten the second step. Its tip lands at E.*

We still took two half-steps. Both still have a squared length of one quarter. But now the direct trip is a whole unit, so its square is **one**.

Something about turning the corner made the difference. Can we find it in the table?

## 7. How can a table recognise a right angle?

*Restore the turn. Erase the lines. Keep the names and two columns of the original table Q.*

| Row | Horizontal test B | Vertical test $2G$ |
|:---:|:---:|:---:|
| O | ○ | ○ |
| A | ● | ○ |
| Y | ○ | ● |
| C | ● | ● |

Cover the vertical column. O and Y look identical. So do A and C. The upward step has disappeared.

Cover the horizontal column instead. Now the sideways step disappears.

One column could fool us. What would it mean for **every** horizontal test to miss the upward step?

Remember how we found an axis before we had a picture. Start with E. Keep all names with E’s row, and all names whose rows share no yes with E. Those are the names on E’s axis.

Now find a unit G whose row says no to every name on that axis. The return rules guarantee one. This is the table’s test for perpendicularity.

*Put a question mark at row Y, column B. Suppose, just for a moment, that it were a yes.*

Could some other point on G’s axis, say Y, answer yes to a horizontal test?

If it did, Y would have a yes somewhere in its row. The return rules would let G borrow that row. Now G would be saying yes in a horizontal column.

Where did that whole column come from? It had to come from another horizontal column of Q. So G would already have had a yes somewhere on E’s axis. Our choice of G rules that out.

That settles every pair of points on the two axes. The original table is symmetric, so reversing the question also gives no. And since every admissible table borrows within each direction, none of those tables can make the two axes see each other either.

## 8. Move both points together

*Highlight O and Y in the horizontal column. Move both one half-step to the right. O lands on A. Y lands on C.*

Here’s the rule for copying a step that we recovered from the table. If two points agree on all the tests in one direction, moving both by the same step preserves that agreement.

Every horizontal test gave O and Y the same answer. So every horizontal test gives A and C the same answer.

*Repeat with O and A, moving both upward.*

Every vertical test gives Y and C the same answer.

Now watch **column A**. In any admissible table, that column comes from some horizontal column of Q. Whichever column it borrows, rows A and C agree there. So we can slide from row A to row C without changing a single answer.

$$
R(C,A)\longleftrightarrow R(A,A).
$$

Do the same thing in column Y, this time using the vertical tests.

$$
R(C,Y)\longleftrightarrow R(Y,Y).
$$

How do we put a number in a cell away from the diagonal? Exactly as before. Find the column on E’s axis that always gives the same answers in row E. If a cell stays dark in every admissible table, it matches zero.

*Let each diagonal value drop into row C. Show numbers only after comparing the full patterns of dots.*

| Recovered readings | Column A | Column Y | Column C |
|---|:---:|:---:|:---:|
| Row A | **¼** | 0 | hidden |
| Row Y | 0 | **¼** | hidden |
| Row C | **¼** | **¼** | ? |

The right angle has done its job. It put the square of each step into **one and the same row**. Let’s cover the answer we measured earlier and see if we can recover it.

## 9. Why can we add across that row?

*Keep row C still. Write $C=A+Y$ over the last column.*

Can we just add two dots? Try it. In Q, E says no to A. Ask twice and you get two noes. But E says yes to $A+A$, because that’s E itself.

The arithmetic happens on the scale we recovered. Let’s see why the scale respects addition.

*Mark J again. Both row C and row E say yes to J. Draw the axis through O and J. Mark D halfway from O to C.*

C and E share a yes at J. That means their rows agree on J’s entire axis. To see why, choose any name on that axis. Either it has J’s row, or it shares no yes with J. In the first case both rows answer yes to the name. In the second, neither can. The agreement survives every allowed change of columns.

That gives us a place where both rows use the same scale.

*Reveal the following window of the quadrupling table. Highlight row C first. Then move down column D and across row E.*

| Quadrupling table | A | Y | D | P |
|---|:---:|:---:|:---:|:---:|
| C | ● | ● | ● | ○ |
| E | ○ | ○ | ● | ● |

In row C, A and Y each match D. In row E, D matches the quarter mark P. As before, one shared yes makes each match hold through every admissible table.

*Pause on column D. It is the one column in this window where both rows light up.*

Why does that let us use the copying rule? Cycling through every allowed table at row C tests the whole direction of C. Any row in that direction with a yes can be borrowed at C. A blank row would give the same answer to everything anyway.

Now use the copying rule twice. In row C, replace Y by D while keeping A fixed. Then replace A by D while keeping D fixed. Each replacement preserves the reading.

$$
A+Y\ \longrightarrow\ A+D\ \longrightarrow\ D+D.
$$

Where did we end up? D was halfway to C, so $D+D$ is C itself. It lies on J’s axis. C and E agree here, so we can switch to row E. In that row, replace each D by P.

$$
D+D\ \longrightarrow\ D+P\ \longrightarrow\ P+P.
$$

We’ve just matched **row C at the sum of the steps** with **row E at the sum of their readings**.

P is one quarter of a unit. Two copies of P land on A. So our two replacements have taken us back to precisely the same mark we found in the doubling table.

*Uncover the last entry in row C. Only now let a plus sign appear between the quarters.*

$$
\underbrace{0.25}_{OA^2}+\underbrace{0.25}_{AC^2}
=\underbrace{0.5}_{OC^2}.
$$

There’s the half we measured before. This time we know why it had to be a half.

*Return to row C. Replace the question mark with the result.*

| Recovered readings | Column A | Column Y | Column $C=A+Y$ |
|---|:---:|:---:|:---:|
| Row C | $0.25$ | $0.25$ | **0.5** |

What failed when we walked straight? The second horizontal step was visible to the very same tests as the first. A and E give different answers in column B. We couldn’t copy the first quarter into the final row.

## 10. Take away the halves

*Stretch one step, then the other. Leave the right angle in place. Call the two displacements X and Y and the endpoint S.*

Did we ever need the steps to be equal?

No. Perpendicularity made S and X agree on every horizontal column. It made S and Y agree on every vertical column. So the very same two matches hold, whatever the sizes of the steps.

Can we still find a test like J, shared by S and E? Take a nonzero vertical step Y. Let Y borrow the row of the vertical unit G. Now Y says yes in column G, since G says yes to itself. That column came from a vertical column of the original table. So we have a vertical test that detects Y.

S gives that same yes. If S shared no yes with E, our definition would put S on the horizontal axis. Then it couldn’t have answered yes to a vertical test. So S and E must share a test. If Y is zero, we’re simply adding zero.

*Mark the new shared test T. Carry the first reading from E’s axis onto T’s axis. Repeat for the second reading.*

How do we find a copy of a reading on this new axis? E and T agree on every horizontal test, because both say yes to E. Let E borrow the row named by the reading. Watch which row T borrows in that same table. It lies on T’s axis and still agrees on every horizontal test. So it gives the right reading for E. And on T’s axis, S agrees with E. That’s the copy we need. For a reading of zero, use O itself.

The two copies can now land in different places. We still replace one step at a time. Each replacement keeps the reading fixed, just as it did with the two halves.

*Read each box in the bottom row slowly. N means the reading of a point against itself.*

| Recovered readings | Column X | Column Y | Column $S=X+Y$ |
|---|:---:|:---:|:---:|
| Row S | $N(X)$ | $N(Y)$ | $N(S)$ |

The point over the last column is the sum of the first two points. We just saw why their readings in a fixed row add with them. So

$$
\boxed{N(X+Y)=N(X)+N(Y)}.
$$

## 11. Pythagoras

*Put the triangle back. Label the lengths of the two legs a and b. Label the direct length c. Draw one square on each side.*

Each reading of a point against itself gives its squared length. So the first box is $a^2$, the second is $b^2$, and the last is $c^2$.

$$
\boxed{a^2+b^2=c^2}.
$$

Try three units across and four up. The readings are nine and sixteen. Together they give twenty-five. That’s the square of the direct length. The direct length is five.

*Return to the original triangle. Write the numbers on the square and its side separately.*

And for our two half-steps? One unit around the corner. About 0.707 units straight across. The square on that shortcut has area **0.5 square units**.

That’s Pythagoras. The right angle is what lets each leg keep its own reading when the other leg is added.

---

## Optional interlude · Why could zero never hide a relationship?

*Retain the original blank-row proof here for a separate cut or play it before scene 5. A zero between two different points in scene 8 is a different question from zero on the diagonal.*

*Return to O. Run the same sequence of tables. Then stop.*

We could try a million tables and still worry that the next one might light up. Let’s settle it without searching.

Suppose x says yes to someone. The return rules give us two things. There’s a unit g in x’s own direction. And there’s an admissible table T in which x borrows g’s row.

*Show the yes at Q(g,g). Copy its row to T at x. The yes is now at T(x,g).*

Read T through its transpose. Start at x. The row match takes us to g. Now ask the transpose about g against x. Turn the page back over. That’s just the yes we’ve already got, at x against g.

$$
(T\star T^\top)(x,x)
\ \longleftrightarrow\ T^\top(g,x)
\ \longleftrightarrow\ T(x,g)
\ \longleftrightarrow\ Q(g,g).
$$

We just built a table with a yes on x’s diagonal. For A, the move to the unit was doubling. Its transpose was doubling too. That’s exactly why quadrupling worked.

What if x is blank? Every column in any admissible table comes from an entire column of Q. Every one of those columns has a no at x. So x stays blank in every table.

The zero column stays blank as well. Nothing can ever light up at E against zero.

*Align the two columns of answers. Circle the one yes that any point with a relationship must have.*

That’s why the only possible match for zero is a blank row.

## Optional follow-up · Back to conjugation

*Place W and G back in their separate directions. Draw U as their sum.*

Last time we tried letting the quarter-turn look the same from both sides of the table. That gave W a diagonal reading of minus one. Adding the perpendicular unit G would give U a reading of zero.

But U says yes to G. So we could build a table that lights up at U against itself. A reading of zero says that no such table exists.

Those two predictions contradict each other. That’s where the sign of the quarter-turn matters.

## Mathematical checks for the presenter

- **Shared axis in scene 10.** [A nonblank Y on G’s axis has a vertical contact](../../pencil/RHPencilInterpolate.lean#L28) by taking the reference and test both equal to G. If no common test exists for S and E, S belongs to E’s axis by definition, contradicting that contact. The explanation by contradiction is a classroom version. [The general fixed-row proof](../../polarization/RHPolarBridge.lean#L36) uses stable comparison with intermediate projections under double negation. The explicit way of copying an already recovered reading follows from [transport](../../pencil/RHPencilFamily.lean#L53), [matching rows and columns by direction](../../profiles/RHViews.lean#L15) and [the shared-test lemma](../../directional/RHBareProjection.lean#L69). It uses value existence from the full datum. It is not a proposed replacement for the earlier constructive proof.

- **Proof in scenes 6–10.** [Addition](../../polarization/RHPolarSelection.lean#L53) calls the [joint projection relation](../../profiles/RHViews.lean#L21) with O to Y and A to C. [Direction and agreement](../../Directions.lean#L11), [a perpendicular unit](../../overlap/RHOverlapPolar.lean#L56), [silence between the two axes](../../pencil/RHPencilAgreement.lean#L55) and [translation of agreement](../../affine/RHAffineGroup.lean#L80) give the two matches. [The proof of polar_pair](../../polarization/RHPolarPair.lean#L74) uses this exact column argument. Use [addition in a fixed row](../../polarization/RHPolarBridge.lean#L96) once with the row fixed at S. With Lean’s argument order this reads $V(X+Y,S)=V(X,S)+V(Y,S)$. No assumption of symmetry for each admissible table is needed. [Worked proof and table checks](pythagorean.md).

- **Starting assumptions.** [The formal input](../../polarization/RHPolarSelection.lean#L46) consists of Q, a positive entry and both returns. The [definition of value](../../polarization/RHPolarSelection.lean#L56) compares $R(y,x)$ with $R(E,z)$. Write $N(x)=V(x,x)$. Points with equal full rows represent the same answer. [The diagonal result](../../polarization/RHPolarSelection.lean#L78) is internal to those hypotheses. An arbitrary binary array need not have these properties.
- **Finding the matching scalar.** [Each admissible table has a yes in row E on E’s axis](../../overlap/RHOverlapColumn.lean#L32). [A shared positive cell determines the table](../../pencil/RHPencilPin.lean#L92). Together these yield [a scalar for every detectable pair](../../pencil/RHPencilValues.lean#L52) and [uniqueness up to rows](../../pencil/RHPencilValues.lean#L108). [Level one and level zero](../../pencil/RHPencilValues.lean#L65) explain why a no in Q tells us only that the reading differs from one.
- **The two factors.** If H has row action h and column action $h^*$, the [two matching identities](../../profiles/RHViewsProduct.lean#L13) and [commutation](../../overlap/RHOverlapExchange.lean#L92) give $R(hx,y)\leftrightarrow(H\star R)(x,y)\leftrightarrow(R\star H)(x,y)\leftrightarrow R(x,h^*y)$. The [two scalar actions](../../polarization/RHPolarAction.lean#L32) give $N(sx)=ss^*N(x)$. [Addition in the first slot](../../polarization/RHPolarBridge.lean#L96), [addition in the second](../../polarization/RHPolarPair.lean#L100) and [orthogonality](../../polarization/RHPolarPair.lean#L40) yield the perpendicular sum rule. This is the squared norm of the position vector from O. It is distinct from the square of hyperbolic distance in the open disk.
- **Zero.** The displayed construction uses [a unit on the same direction](../../pencil/RHPencilCommon.lean#L24), [transport to it](../../pencil/RHPencilFamily.lean#L53), [closure under transposition](../../polarization/RHPolarRead.lean#L25) and [closure under reading through](../../profiles/RHViewsProduct.lean#L28). It is a short derivation from these lemmas. The [Lean proof of diagonal detection](../../polarization/RHPolarRead.lean#L54) uses a contact on x’s own direction and visibility. [The zero criterion](../../polarization/RHPolarRead.lean#L85) precedes the [argument excluding a self-adjoint quarter-turn](../../polarization/RHPolarAction.lean#L68).
- **Example window.** In the real slice of the illustrative complex model take $E=(1,0)$, $G=(0,1)$, $A=E/2$, $Y=G/2$, $B=2E$, $J=E+G$, $C=J/2$, $D=J/4$ and $P=E/4$. Each displayed scale s borrows the Q-row of $sx$. The quantifier in the definition ranges over all admissible tables. The displayed samples alone cannot certify silence.
