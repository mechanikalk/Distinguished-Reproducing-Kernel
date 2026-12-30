# What is half a flip?

*Continue from [Can this world reproduce its own answers?](real-plane-return.md). Keep E at the right end of the diameter, F at the left, G at the top, and O in the middle. A filled circle means yes. Whenever several names have the same complete row, follow the row.*

## 1. The almost perfect answer

*Turn E up to G, then G across to F. Freeze after the first turn.*

We wanted to get from E to F in two identical moves. And there’s a beautiful answer sitting right in front of us.

Half a flip. Then the other half.

So why did our table reject it?

*Show just the four rim points and the four questions they ask.*

| Q | E | G | F | −G |
|---|:-:|:-:|:-:|:-:|
| E | ● | ○ | ○ | ○ |
| G | ○ | ● | ○ | ○ |
| F | ○ | ○ | ● | ○ |
| −G | ○ | ○ | ○ | ● |

Look at E and G. Different rows. And I can’t see a single question where they both answer yes. That looks like one direction.

*Pull back. Reveal J, the intersection of the two tangents. Slide just one more column into view.*

| Q | E | G | F | −G | **J** |
|---|:-:|:-:|:-:|:-:|:-:|
| E | ● | ○ | ○ | ○ | **●** |
| G | ○ | ● | ○ | ○ | **●** |

There it is. J says yes to both of them. And that one column rules out G as the first stop.

This is why we kept the points outside the disk. One of them just changed our answer.

## 2. Let the rule tell us what has to exist

*Fade the picture away. Leave E, F and an empty space for a name. From here, ask what a table satisfying both returns must do.*

Keep the question that defeated the real plane. Does F say yes to itself?

Yes. So the route from E has to return a yes in column F. We’re using Q as the middle table. Looking up a row of Q in Q leaves the row alone.

*Show two identical T cards. Flip over the first card and write W under it.*

Which row of Q does T give us at E? We don’t know yet. Let’s call it W.

Now go to row W of that very same table T. Where must it take us?

The route stays in our direction. And in this direction only F’s row says yes to F. So we have

$$
E\xrightarrow{T} W\xrightarrow{T} F.
$$

Could W be E? Then the first move leaves us at E, and so does the second. Could it be F? Then E and F would both go to F, and we would have lost the distinction between two different rows.

We need a third row. And we can already say what job it does.

## 3. How a row becomes a number

*Replace the name E with 1. Leave a small E underneath. Do the same with F and −1.*

Remember the move that takes E halfway toward the center? We called it halving. How did we recognize it?

By where it sent E.

There’s a theorem in this development that makes that trick work here. Once we know which live row replaces E, the rest of the admissible table is determined.

So let’s name a move by where it sends 1.

And now we have a way to multiply. To multiply W by a point, use the move named W on that point.

*Highlight the first arrow, then the second.*

The first arrow tells us the name of the move. The second tells us what happens when we apply that move to its own name.

$$
W\cdot W=F.
$$

What do we usually call a number whose square is minus one?

*Pause. Write i under W.*

## 4. Where do the other two steps go?

*Leave the first two arrows in place. Keep the next two destinations hidden.*

Here’s the part that makes this a turn. The recovered moves preserve addition. So if two points cancel, their images have to cancel too.

E and F cancel. E goes to W. Where must F go?

*Reveal −W.*

To the opposite of W.

Now W goes to F. So where must the opposite of W go?

*Reveal E. Arrange the four rows around a circle for the first time.*

$$
E\longrightarrow W\longrightarrow F\longrightarrow -W\longrightarrow E.
$$

![Four distinct tables followed by a return to Q.](incidence-turns.png)

*Follow row E across the four tables. The next turn restores the first table. [Why do we show just five names?](from-rows-to-lines.md#how-big-does-the-table-have-to-be)*

Try a point we never marked. Take two steps along E and one along W. After the turn, those two E steps become two W steps. That W step becomes one step back along E.

*Move a dot from (2,1) to (−1,2). Turn the two component arrows with it.*

The same thing happens to every whole-number combination.

$$
aE+bW\quad\longmapsto\quad -bE+aW.
$$

That’s the familiar quarter-turn. We can finally draw the picture we wanted.

## 5. Whose circle is this?

*Bring back the original disk. Mark G in one color. Magnify the single direction of E separately, with W at the top. Keep the two drawings labeled.*

This is the dangerous moment. The two circles look exactly alike.

On the old disk, going up meant moving into the second coordinate. In the new picture, everything we’ve drawn fits inside the **first** coordinate.

Here’s one model where you can see the difference.

$$
E=(1,0),\qquad G=(0,1),\qquad W=(i,0).
$$

In this model E says yes to precisely the questions whose first coordinate is 1. W says yes to precisely the questions whose first coordinate is i.

Can any question have both first coordinates?

*Sweep across the two complete rows. Leave the yeses in disjoint bands.*

So E and W really do belong to one direction. E and G still share J.

Look back at those first four rows. If we replace G by W and −G by −W, the little square of answers looks exactly the same. The difference lives in all the questions we left out.

## 6. Put the question back

*Highlight the T row at E and the Q row at W. Then highlight the T row at W and the Q row at F. Light the entry in column F.*

We started at E. We used exactly the same table twice. And there’s the yes at F that we could never get back on the real line.

But I promised you could change the middle table. Try doubling.

$$
E\longrightarrow W\longrightarrow 2W\longrightarrow 2F.
$$

Starting directly at F and doubling also takes us to 2F. So every question gets the same answer.

Why does this work for every allowed middle table? The recovered moves commute. Slide the middle move past the second turn, and the two turns sit next to each other. They make one flip. Then you ask whatever question you had in mind.

*Leave the two arrows from E to F on screen. Trace the route through −W in the other direction.*

We could have gone the other way around. Both choices give us the same flip. What can the table tell us about the difference between them?

## Mathematical checks for the presenter

- **Input.** The starting point is [one contact and the two returns](../../polarization/RHPolarSelection.lean#L46). The first scene uses the failed real model with $J=(1,1)$. From scene 2 onward we reason about a relation satisfying the full input. The table need not supply a unique name per row. The [definition of direction](../../Directions.lean#L10) and [direction preservation by full matches](../../profiles/RHReadingFamily.lean#L85) matter here.
- **Why the endpoint is forced.** Write $h(x)$ for the Q-row matching T at x. The empty table cannot give the required yes. $E$ belongs to $A_F$ because $F$ belongs to $A_E$ and the definition is symmetric in those two names. Thus $h(h(E))$ belongs to $A_F$. Its yes in column F overlaps the yes of F itself, excluding the disjoint alternative in the definition of $A_F$. The complete rows must agree. The [reverse matching of columns](../../profiles/RHReadingFamily.lean#L28) ensures unequal rows stay unequal. This argument only uses the one test once the opposite unit is available.
- **Why multiplication is legitimate.** [Local return](../../polarization/RHPolarLocal.lean#L19) supplies the hypotheses for [unique transport, repeated readings and commutation](../../pencil/RHPencilFamily.lean#L23). The [definition of multiplication](../../polarization/RHPolarSelection.lean#L54) uses the same admissible table at the unit and at the argument. The [single-cell theorem](../../pencil/RHPencilPin.lean#L92) even identifies two admissible tables sharing one positive cell. These are results under the return hypotheses, far stronger than a property of an arbitrary array of yeses.
- **Why four steps.** [The current entry theorem](../../residual/RHResidualReturn.lean#L20) supplies a [Turn on the unit axis](../../RHLattice.lean#L16). The marked structure used internally is available through [selection](../../polarization/RHPolarSelection.lean#L46) and [recovery](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-area/RowAreaReturn.lean#L65). In that structure [paired moves preserve addition](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-arithmetic/ReturnArithmeticGroup.lean#L157). [The full orbit theorem](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-arithmetic/ReturnArithmeticNegation.lean#L340) provides a simultaneous motion preserving contact, so the four displayed rows all have self-contact. Two steps take every row to its opposite. [Four is the least positive period](../../RHMotion.lean#L53) on each live row. [Two roots of the same square agree or are opposite as rows](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-order/ReturnOrderRoots.lean#L73). The [perpendicular frame motion](../../FRAMES.md#L29) is a different operation.
- **Coordinate illustration.** In $\mathbb C^2$ set $Q(p,q)$ exactly when $p_1\overline{q_1}+p_2\overline{q_2}=1$. This extends the old real slice. For $p=(z,0)$ with $z\ne 0$, a yes requires $q_1=1/\bar z$. For $p_2\ne0$ a common yes with E is obtained by choosing $q_1=1$ and $\overline{q_2}=(1-p_1)/p_2$. Thus $A_E=\{(z,0)\}$. The turn table $T(p,q)=Q(ip,q)=Q(p,-iq)$ matches whole rows and columns on each axis. The four columns in the demonstration show a restriction of these matches. The continuous circle is a drawing in this model. The four-step result by itself does not identify all recovered scalars with the complex numbers or justify choosing the second return as an axiom.
