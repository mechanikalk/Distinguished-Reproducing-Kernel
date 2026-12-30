# How can a table contain a line?

*After the [first four names](klein-reconstruction.md#2-the-first-four-names), cover the picture on the right.*

![In Q, A, C and K light up in B. N, C and H light up in D. C lies at their intersection.](from-rows-to-lines.png)

## 1. What would make two names different points?

Look at A and C. Both answer yes to B. Could they be two names for one point?

Uncover D. A says no. C says yes. If we merged A and C, what answer could we possibly put under D?

One disagreement separates them. To put two names together we need agreement under **every** column. A point is what remains when we group all the names with the same complete row. Lean calls this comparison [Contact.Row](../../Directions.lean#L8).

Replacing a name by another with the same row preserves every answer when reading across. [Symmetry from the first return](../RHRowMatching.lean#L41) makes that replacement safe when reading down a column too.

## 2. What could a line be?

Keep your finger on B at the top. Follow its column down. Collect the points where you see a filled dot. We have found A, C and K so far. Call the whole collection $L_B$.

Now find B on the left. Go across until you reach the very same column B. The circle is empty.

*Reveal the gold line. Put B on the horizontal axis, away from the gold line.*

B has two jobs. As a row name it identifies a point. As a column name it selects a collection of points. Point B belongs to its own collection precisely when the diagonal cell is filled.

## 3. Why does this list behave like a line?

A single yes holds an entire reading fixed. Pick any question T in [B’s direction](../../Directions.lean#L11). By definition there are two possibilities.

- T has the same complete row as B. By symmetry it has the same column. Every point collected under B answers yes to T.
- T and B have no common yes. Nobody collected under B can answer yes to T. Otherwise that point would be a common yes, by symmetry.

So anyone in the collection agrees with A on **every** question in B’s direction. Conversely, anyone who agrees with A in that direction must answer yes to B itself. This uses [common contact gives agreement](../../directional/RHBareProjection.lean#L69).

In the recovered affine structure, [moving two points by the same step preserves that agreement](../../affine/RHAffineGroup.lean#L80). Try the step from A to C. It carries A to C and C to K. Since the first pair agreed, the second pair agrees too. C answers yes to B, so K must also answer yes to B.

*Cover the cell at K against B before the step. Reveal it afterwards.*

Repeating one step finds only some points on the line. The full column contains them all. Below we check exactly which straight line it is in the tutorial model.

## 4. Can we find a point by intersecting two lines?

Follow D down. You see N, C and H. Keep just the rows with a yes under **both** B and D.

*Reveal the violet line. Leave C lit.*

C is the only such point in this example. We located the crossing by comparing two lists. We never had to choose where the top of the page was.

## 5. What about a line through O?

O answers no everywhere. A list of yeses from a single column will always miss O.

Fix A. Keep every point with A’s complete row. Also keep every point that never shares a yes with A in any column of the full table. This is [Contact.A](../../Directions.lean#L11) at A. In the drawing we get the dashed line through O, A, E and B.

The full table matters. Seeing no shared dot in a small crop cannot settle that last test.

## Check the drawing after the reconstruction

The [complex example](quarter-turn.md#mathematical-checks-for-the-presenter) uses
$Q(p,q) \iff p_1\overline{q_1}+p_2\overline{q_2}=1$ on pairs of complex numbers. The drawing shows points with real coordinates. In this slice a column $(u,v)$ selects the points satisfying $ux+vy=1$.

- $B=(2,0)$ gives $2x=1$. The height is free. This is the entire gold line in the drawing.
- $D=(0,2)$ gives $2y=1$. The horizontal position is free.
- Together they give $C=(1/2,1/2)$. The equations also fix a unique point in the complex example.
- Every real affine line missing O has an equation $ax+by=c$ with $c\ne0$. Divide by $c$ to find its column. A point off the line OA has a common test with A, obtained by solving two independent equations. A different multiple of A cannot pass the same test as A.

The other names are $O=(0,0)$, $A=(1/2,0)$, $K=(1/2,1)$, $N=(0,1/2)$, $H=(1,1/2)$, $E=(1,0)$ and $G=(0,1)$. D follows the original disk lesson. It is the point later labeled $2G$ in the film.

This is a finite view of an infinite relation. [The full return hypotheses](../../polarization/RHPolarSelection.lean#L46) apply to that relation. [Every nonempty finite collection of rows misses some complete row](../../thermodynamics/ThermalReturn.lean#L20). The real plane by itself [fails the second return](real-plane-return.md#6-the-one-yes-we-cant-get-back).

## How big does the table have to be?

![Four distinct readings Q, T, T squared and T cubed. One more quarter-turn restores Q.](incidence-turns.png)

This time we keep just five names. O is the blank. On the first complex coordinate E, W, F and −W stand for 1, i, −1 and −i. The vertical point G of the earlier picture lies in a different direction from W.

Q is the original relation. T borrows the row one turn ahead. Superscripts count repeated [row matching](../../profiles/RHViews.lean#L30). At E the borrowed row runs through E, W, F, −W and back to E. The third turn undoes one forward turn. The fourth returns **every** row. In the coordinate example each step multiplies the row name by i, so four steps multiply it by 1. The [period theorem](../../RHMotion.lean#L53) states the return and the absence of an earlier return for a live row.

Try widening the original Q on the left.

- **Five names.** We can follow one whole orbit with O alongside.
- **Six names.** Add A, halfway to E, on both sides. The visible row of A looks just as blank as O.
- **Seven names.** Add B, twice as far out as E. Now A and B have a yes at each other. O stays blank.

A display can stop at any stage. To keep whole quarter-turn orbits, add the other three turns of each new nonblank point as well. With one representative per row, a finite collection containing O and whole orbits has size 1, 5, 9, 13 and so on. This condition only keeps the selected names together under turning. The full datum also supports [counting without repetition](../../../concise-ch2-cp2/verification/work-intrinsic-return-row-order/ReturnOrderNumerals.lean#L94). No finite crop exhausts it.

## Could everything start with one yes?

[Step through the table](incidence-window.html) · [See all 2,500 cells](incidence-50.png) · [Download the 0/1 matrix](incidence-50.csv) · [Look up the names](incidence-50-key.csv)

Put a single yes on the page. Call its row and column E. Cover everything else.

**Read the row.** If E is the only name in existence, it matches itself. Look up the only cell and you get yes again. [Reading Q through itself](../../profiles/RHViews.lean#L31) has no instruction for creating a name. In fact this works at every size. The original row is a match, and any other match gives the same answer at the requested column.

**Ask what the yes requires.** Now suppose we are looking at part of a solution to the [datum](../../polarization/RHPolarSelection.lean#L46). The datum begins with a yes somewhere. The [first return gives us a pair of self-contacting names](../../directional/RHBareProjection.lean#L117). We choose one of them as E. The yes at E must come back through a blank O. By [symmetry](../../directional/RHBareProjection.lean#L17) O is also a blank column.

| Q | E | O |
|---|:-:|:-:|
| E | ● | ○ |
| O | ○ | ○ |

Try to perform a [joint projection](../../profiles/RHViews.lean#L21) with these two names. We need a row that answers yes somewhere and stays silent on every question in E’s direction. O fails the first test. E fails the second because E is in its own direction and answers yes to E. There is no projection to take us from a yes to the blank. Formally, without any allowed projections, every predicate on pairs is invariant. Even the predicate “the second row is blank” then prevents the required link.

**Uncover G.** The other name supplied by the first return answers yes to itself and no throughout E’s direction. Try covering the last column and row below.

| Q | E | O | G | J |
|---|:-:|:-:|:-:|:-:|
| E | ● | ○ | ○ | ● |
| O | ○ | ○ | ○ | ○ |
| G | ○ | ○ | ● | ● |
| J | ● | ○ | ● | ○ |

With J hidden, E and G have no common yes. If they never shared a yes, the [definition of direction](../../Directions.lean#L11) would put G in E’s direction. G would have to answer no to G. Yet G answers yes to G. **There must be a question both answer yes to.** E, O and G each fail. Uncover J.

The need for a common question followed from the rule. We used the tutorial coordinates to fill the illustration, including the last diagonal cell. E is (1, 0), G is (0, 1) and J is (1, 1). Here J reads 2 against itself, so the test for exactly 1 gives no. The order of discovery is ours. The argument gives necessary witnesses and leaves open whether a finite initial record and an extension rule can recover the whole relation.

### Can a larger table have the same rank?

Keep O, choose twelve real points with nonnegative coordinates and include all four turns of each. This gives 49 names. Now add P = (¼, 0). For P to say yes to a column, its first coordinate must be 4. We have no such column yet. P looks just like O.

![Rows 2 and 50 both appear blank in the 50 by 50 table.](incidence-50.png)

Add R = (4, 0). P and R answer yes to each other and nowhere else. O is still blank. The little block on P and R is now $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. It contributes two independent rows without changing any old entry.

| Names | Distinct visible rows | Rank of the 0/1 matrix over the rationals |
|---:|---:|---:|
| 49 | 49 | 48 |
| 50 | 49 | 48 |
| 51 | 51 | 50 |

[The calculation](source/incidence_window.py) uses exact fractions. Matrix rank counts independent yes/no patterns. It differs from the number of coordinates per point and from the number of times we have applied a rule.

### What can start from one row?

The [paired replacement construction](../../../v2/papers/compact-dual-and-riemann/DRK-Lean-1.2/proof/ThermalThree.lean#L280) really does start with a single row type, the complete row of E. Its next step uses comparisons defined on the surrounding relation. For example, [the first step](../../../v2/papers/compact-dual-and-riemann/compact-dual-selection.tex#L1157) produces E and 8E among its outputs. The blank first occurs among those outputs at step three. It was already available in the surrounding relation. That sequence and our order for uncovering cells answer different questions.
