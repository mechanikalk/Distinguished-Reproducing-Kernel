# Where do numbers come from?

*A proposed five-film sequence after [From the table to Pythagoras](length-film/pythagoras/From%20the%20table%20to%20Pythagoras.mp4). The first scene is written out for discussion.*

## 1. Can counting ever bring us back to zero?

*Freeze the last triangle. Leave the labels ½ on its legs. Erase everything else.*

We just spent a whole film explaining why these two squares add. But look at what we wrote on the very first step.

Half.

Half of what? And if all we have is a table of yeses and noes, how did we even get one?

*Erase ½. Restore the table. Slide along a completely dark row and label it O. Find a filled dot on the diagonal. Give its row and column the same label E.*

Here is a point that says no to everything. And here is a point that says yes to itself. We can use the first as our starting point and the second to set our scale.

*Slide a copy of the arrow OE to start at E. Withhold the ruler. Mark its tip B. Repeat, leaving each landing point visible.*

Remember how we copied the upward step of our triangle? Let's do exactly that with this one. Each time, start wherever you just landed.

Which of these landings do we have to keep?

*Try to erase B. The arrow from E lands in the empty space.*

If we keep the start, and promise to keep the next landing every time, we have to put B back. The same goes for the next one. Take only the landings that this promise forces us to keep. That's our first candidate for the counting numbers.

*Bend the path into a small clock. After a few steps the hand wraps around.*

Wait. A clock keeps that promise too. Why couldn't the table run out of new answers?

*Make the rows reached after two and five steps identical. Undo one step on both paths, then one more. The two-step path is back at O. The longer one has three steps left.*

If two landings ever gave exactly the same row, we could undo their common steps. Some positive number of steps would have to take us all the way back to the blank.

*Bring back the previous film's square. Beside it draw a perpendicular leg of unit length. Build the new square on the shortcut. Copy that side down to become the first leg in the next picture.*

Here is what the clock is missing. We can keep a second record of each landing. Start with a square of area zero. After one step we have a unit square. To add another unit of area, take the side we already have and go one unit at right angles. Pythagoras gives the new square exactly the area we need.

*Show areas 0, 1, 2, 3. The counter uses the areas. Keep the changing side lengths unlabelled.*

Could one of those new squares ever have zero area? Our table says a zero squared length belongs to a blank row. And the new corner still answers the vertical unit test. That one dot rules out the blank, every time.

*Unbend the clock. Write 0, 1, 2, 3 under O, E, B and the next point. Keep the right triangles underneath.*

That's why we can keep counting. And now we know what one means. Can we find half of it?

### What just did the work?

- **Starting structure.** The [formal input](../../polarization/RHPolarSelection.lean#L46) is a relation with a positive entry and two return conditions. It supplies a self-yes point. We choose one as E. The [first return](../RHRowMatching.lean#L41) supplies a blank. Equal complete rows stand for the same answer. The unit need not have a unique name.
- **Which rows count?** [The definition of a count](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-order/ReturnOrderCount.lean#L37) takes the least collection containing the zero row and closed under adding E. It includes zero. The clock tests the limits of that definition alone.
- **Why can we repeat the square construction?** The picture uses the real plane. In the recovered arithmetic, [a square has a root fixed by conjugation](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-order/ReturnOrderBase.lean#L37) by the definition used here. [The sum stays in this class](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-order/ReturnOrderNorm.lean#L62). This step supplies a new side for the next picture. A rule giving the area alone would leave that existence question unanswered.
- **Why is a new area never zero?** [The zero-sum argument](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-order/ReturnOrderCone.lean#L37) uses the two roots as perpendicular coordinates. If the sum of their squares vanished, both coordinates would vanish. The unit cannot vanish. This is how [positivity of the next count](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-order/ReturnOrderCounting.lean#L42) enters the [proof that the labels never cycle](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-order/ReturnOrderNumerals.lean#L94).
- **Scope.** These arithmetic lemmas use the [marked structure](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-datum/ReturnRowBase.lean#L50). The comparison with ordinary natural numbers uses Lean's existing natural numbers to index the walks. The mathematical result identifies the generated rows and separates the counts.

## 2. Where did the half come from?

*Run the unit step backwards from O. Then play a step of unknown size twice, ending at E.*

Undoing a count gives its negative. Now ask for a step A with A + A = E. We already know how to double. The proof uses the inverse of doubling to find A. If two proposed answers both work, their complete rows agree. Write ½ only now.

Repeat the experiment with three copies landing at two units. The landing rule gives ⅔. Taking six copies to reach four units produces the same reading. To check it, double the first equation and use uniqueness for the six-copy test.

A rational reading x is one for which some nonzero count d sends x to a signed count n. This recovers fractions and their equality without first choosing a preferred numerator and denominator.

*Source trail* · [Signed counts](../../RHWhole.lean#L16) · [Halving](../../hp-prime/HJCenter.lean#L19) · [Inversion for a nonzero factor](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-arithmetic/ReturnArithmeticProduct.lean#L101) · [Rational readings](../../RHZonalRational.lean#L16)

## 3. What makes five prime?

*Give the viewer six identical unit squares. Arrange them in two rows of three. Remove one.*

Can we still make a rectangle with at least two rows and at least two columns? A two-by-two rectangle uses four tiles. Adding even one whole row or column takes at least two more. Five falls in the gap.

A count greater than one is prime when every product of counts giving it has a factor of one. We are testing a property of the counts. We must keep track of the allowed factors. If we let every nonzero rational act as a factor, each already has a rational inverse.

*Leave the five tiles on screen. Ask whether there is another kind of multiplication in the table.*

*Source trail* · [Prime among counts](../../number-theory/CountDivisibility.lean#L21) · [The argument for five](../../RHPrimeFive.lean#L19)

## 4. Why does five split while three stays prime?

*Restore the quarter-turn. Take two unit steps and one turned step. Reflect the result.*

The recovered scalar i has i² = −1. Give it one of its two orientations. Using whole numbers of steps and turned steps generates the Gaussian integers a + bi. The grid is a picture of scalar arithmetic. The earlier triangle's vertical unit G and the scalar i have different roles.

The step 2 + i has squared length 2² + 1² = 5. Its reflection is 2 − i. Build the tilted square on that step. Its area is the product of the step and its reflection.

$$
(2+i)(2-i)=4-i^2=5.
$$

Each factor has norm 5. A Gaussian unit has norm 1, so both factors are nonunits. In this grid an ordinary prime splits precisely when it is a sum of two integer squares. Three cannot be one. The only squares small enough are zero and one.

*Source trail* · [Turn and Gaussian integers](../../RHLattice.lean#L16) · [Changing orientation and multiplying](../../RHLattice.lean#L109) · [Conjugation](../../RHNorm.lean#L43) · [Squared norm](../../RHNorm.lean#L106) · [Splitting criterion and examples](../../number-theory/CountQuadratic.lean#L112) · [Three stays prime](../../number-theory/CountProgression.lean#L185)

## 5. How much of the complex plane have we recovered?

*Keep the grid. Add the halfway marks. Then place a point whose location we have yet to measure. Reflect it. Draw the segment between the two.*

The midpoint of a scalar z and its conjugate is fixed by reflection. Call it a. The leftover part reverses under reflection. Undo a quarter-turn and it becomes another fixed scalar b. This gives z = a + ib.

Test it first at 2 + i. Then move to ½ + ⅔ i. A grid of whole steps misses the second point. Allowing rational steps still leaves a question from the triangle. Where is the side whose square is two?

The [decomposition in Lean](../../polar/RHPolarAngularParts.lean#L45) applies to every aligned scalar. Identifying its fixed scalars with the entire standard real line requires a separate argument. In the familiar real model, allowing all real a and b gives the ordinary complex plane. The last question for the viewer is what would force every real position to exist.

## A distinction for the presenter

**Which operation must stay inside?** [Moorhouse's first examples](https://ericmoorhouse.org/handouts/Incidence_Geometry.pdf#page=9) keep incidence information while changing the drawing. His [affine plane axioms](https://ericmoorhouse.org/handouts/Incidence_Geometry.pdf#page=15) specify a unique joining line and a unique parallel. In [§9](https://ericmoorhouse.org/handouts/Incidence_Geometry.pdf#page=57) he studies closure under joining points and intersecting lines. Compare the [Lean composition theorem](../../profiles/RHViewsProduct.lean#L28). Once Q is symmetric, reading one admissible table through another produces another admissible table.

**What must come back exactly?** Take just the three vertices of a triangle and its three side lines. Joining any two vertices gives a side. Intersecting any two sides gives a vertex. The configuration is closed in the sense of §9, with the allowed degeneracy. Label each column by the vertex opposite its side.

| Vertex | Side BC | Side CA | Side AB |
| --- | --- | --- | --- |
| A | ○ | ● | ● |
| B | ● | ○ | ● |
| C | ● | ● | ○ |

This incidence table is symmetric. Every row has two yeses. Try to start the first return. Where is the blank? There is none. This encoding fails before we even test the second return.

In [polar_select](../../polarization/RHPolarSelection.lean#L46), the two return conditions are hypotheses. The conclusion supplies the selected pair of rules, their joint uniqueness for each chosen unit, and [the exact recovery of Q from the partner rule](../../polarization/RHPolarSelection.lean#L65). The question of what compels those two starting requirements remains distinct.

For a broader reference, Moorhouse's [own reading list](https://ericmoorhouse.org/handouts/Incidence_Geometry.pdf#page=239) recommends Buekenhout's [Handbook of Incidence Geometry](https://www.sciencedirect.com/book/edited-volume/9780444883551/handbook-of-incidence-geometry). For geometric arithmetic compare [Hilbert's construction of segment addition and multiplication in §15](https://math.berkeley.edu/~wodzicki/160/Hilbert.pdf#page=35). Its starting assumptions differ from the two returns.
