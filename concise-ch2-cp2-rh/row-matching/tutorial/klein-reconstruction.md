# Where do the rules of logic come from?

## Can a table remember a world?

*Script for discussion. Italics are visual directions. The main story ends with two parallels. The two short follow-ups can be played in either order.*

### 1. Erase the picture

Where do the rules of logic come from?

Imagine a world made entirely of relationships. What could its inhabitants work out about the world they live in?

Let me show you a world where we can answer a little piece of that question.

*Show the disk, A and C on one vertical chord, B outside, O at the center. Keep D hidden. Extend the picture past the rim.*

Here’s a funny way of keeping a picture. I give every point a name. Even the points outside the circle get names.

See B? Draw the two tangents from B to the circle. Join the places where they touch. Now I can ask a yes-or-no question about any point I like.

Does it lie on B’s line?

*Extend the chord in both directions. Flash the two entries at A and C in column B.*

A does. C does. O doesn’t.

But how would you do that for a point *inside* the circle? You can’t draw those two tangents from A.

*Mark one radius as one unit. Show B two units from O. Its line crosses the ray from O to B at A, half a unit out.*

Watch what happens when I multiply those distances. Twice one half is one. And that product stays at one wherever I put B outside the circle.

*Show the two labels separately, then the product $2\times\tfrac12=1$. Move B inward. The foot of its line moves outward.*

Here’s the rule for the whole picture. Measure how far the point is from O. Take the reciprocal. Go that far along the same ray, and put a line across it at right angles.

When the point is halfway to the rim, its line is twice as far out. When the point is on the rim, it’s sitting on its own line. And as the point moves toward the center, the line runs away.

At the center itself there’s no finite line left. We record no everywhere.

*Freeze the picture. Put the test above the table in words. “Does the row point lie on the column point’s line?”*

*Replace the picture with the table. Shuffle the names in the same way along both sides. Keep the row and column with the same name paired.*

Now I take the picture away. You get to keep every answer. No positions. No angles. No distances.

Could you find the circle again?

*Pause. Leave the picture offscreen.*

### 2. The first four names

Let’s start with the four names we just saw.

| Q | A | B | C | O |
|:-:|:-:|:-:|:-:|:-:|
| A | ○ | ● | ○ | ○ |
| B | ● | ○ | ● | ○ |
| C | ○ | ● | ○ | ○ |
| O | ○ | ○ | ○ | ○ |

A and C give exactly the same answers. So, are they the same point?

*Hold. Reveal only the new column D.*

|   | D |
|:-:|:-:|
| A | ○ |
| B | ○ |
| C | ● |
| O | ○ |

One new question separates them.

There’s a trap here. If I get to choose the questions you see, I can make two different points look identical. I can even make the whole circle disappear. Look at the diagonal of that first table. There isn’t a single yes.

From now on, imagine you have the **whole** table. The four names are a little window into it. When we say “nobody,” we mean nobody in the whole world.

*For a closer look at the step from names to geometry, [follow two columns to their intersection](from-rows-to-lines.md).*

### 3. Find the circle without drawing it

*Show names in a scrambled list. Move two copies of the same name to the row and column slots. Keep each successful name lit in the list. Do not arrange the list into a circle yet.*

What’s the one question we can ask about a point without picking a second point?

Does it say yes to itself?

*Pause. Reveal a single example of a point on the rim and its tangent.*

On the rim, the two places where the tangents touch come together. The line belonging to that point is the tangent right there. So the point lies on its own line.

Outside, the line cuts across the disk and misses its owner. Inside, the line lies beyond the rim. The center has no line at all.

So every yes on the diagonal gives us a point on the rim. And we have them all.

*Collect those names under “rim.” Leave them unordered.*

We have the circle as a collection of names. We still don’t know their order around the rim.

### 4. Find the center and the inside

Which name never says yes to anybody?

*Find the unique completely empty row in the full table. Reveal O.*

There’s our center. Every other point has a line somewhere in the plane, so every other row has a yes somewhere. That’s why it mattered that we kept the points outside the picture.

Now take any column. Cover everything except the rim names we just found. How many yeses are left?

*Reveal B’s column first. Label the two rim hits U and V. Then repeat with U, A and O.*

| Column | Rim names that say yes | What we learn |
|---|---|---|
| B | U and V | B is outside |
| U | U alone | U is on the rim |
| A | None | A is inside |
| O | None | O is inside, and its entire column is empty |

Two hits mean the line cuts the circle twice. One means it just touches. Zero means it misses the rim altogether, or there’s no line.

That gives us the inside of the disk. We found it without asking how far anything was from the center.

### 5. Read a straight line

Go back to B’s column. We already have its two ends, U and V. Now uncover all the inside names that say yes in that column.

*Light up A and C. Reveal the other inside hits. Only now lay the names out as a chord, with hollow ends at U and V.*

There’s a whole line in the Klein model of hyperbolic geometry. Its points are the inside hits in that column. A and C both lie on it.

Every line in this picture that misses the center has a column of its own. To see why, take the two ends of any such chord and draw their tangents. They meet at the name whose column we need.

But try it with a diameter.

*Turn the chord until it passes through O. Its pole recedes out of frame. The tangents become parallel.*

No finite name is going to work. And you could have told me that without the picture. O’s row is blank. No column ever picks O.

How do you reconstruct a line that nobody recorded?

### 6. The missing diameters

*Hide the geometry again. Place the rows for A and C above one another. Then replace C by B.*

A and C have a yes in the same place. Column B. We already know what that means. A recorded line passes through both of them.

Now ask the same question about A and B.

Can you find a column where both say yes?

*Pause. Show the full sets of yes answers as two disjoint sets. A finite sweep of cells cannot certify this.*

There isn’t one.

Two different points determine a straight line. We just accounted for every line that misses the center. So if two different points share no yes, where must their line go?

*Reveal O between the two rows. Draw the full straight line through O, A and B. Show A and B on the same side of O, with B outside the circle.*

Through the center.

Keep A fixed. Gather every point that shares no yes with A. Put A itself back in, because it certainly shares a yes with itself. If several names have A’s complete row, put them back in together.

*Add the two rim names on this line. Keep only interior points to show the open diameter.*

We just recovered the line through A and the one point that never says yes.

### 7. The world gives away its geometry

*Bring back B’s chord and the center O. Keep U and V hollow. O is off the chord.*

Here’s a familiar question. Through a point off a line, how many different straight lines can you draw that never meet it?

Let’s ask the table.

Use the missing-line trick with U. That gives the diameter through O and U. Do it again with V. These have to be different diameters. U and V share a yes at B, so their own line misses O.

*Reveal the two diameters one at a time. Zoom into the hollow endpoints.*

The first one seems to meet our chord right here, at U. But is U a point **inside** this world?

No. U is on the rim. It says yes to itself.

And the other diameter? It meets the chord at V, another point on the rim.

*Erase the rim from the set of allowed points. Leave three open chords. Highlight O and the two distinct directions through it.*

Two different lines through O. Neither meets our original line anywhere inside the disk.

That’s where the ordinary parallel rule breaks. And the last step was a question about which names two lists have in common.

*Hold. A and C stay lit. Restore the original four-name window alongside the recovered picture.*

Where did that rule come from? We used the same logic all along. We changed which points count as part of the world. On the whole sheet those lines meet. Inside the disk they don’t.

## Follow-up A · How far apart are two names?

*Use the recovered full affine lines for this construction. In this scene “parallel” means disjoint in the whole affine plane. Once the construction is complete, go back to the open disk.*

We can tell which points lie on a line. Could we make a ruler?

Here’s the only trick we need. I give you two points, U and P. Can you take the step from U to P one more time?

*Choose W off their line. Through W draw a parallel to UP. Through P draw a parallel to UW. Call their intersection J. Through J draw a parallel to WP. Call its intersection with UP the point S. Animate the two parallelograms U–P–J–W and W–J–S–P.*

The first parallelogram copies our step onto the line above it. The second copies it back, starting at P. All those lines and all their intersections are available in the table.

Now let U and V be the ends of a chord, and take P anywhere inside it. Double the step from U to P.

If you land inside, P was in the first half. If you land on V, it was exactly halfway. If you go outside, it was in the second half. In that last case, double from V instead.

*Show the surviving half stretched back over the original chord. Repeat. A row of binary digits accumulates.*

Each time, we get one more bit of P’s position along the chord. We can keep going as far as we like.

Take the diameter through A. Call its ends F and E, with E on A’s side. Doubling from F through O lands on E. Doubling from O through A also lands on E.

*Reveal F, O, A, E at fractions 0, ½, ¾, 1. Show the two endpoint ratios below O and A.*

O divides the chord one to one. A divides it three to one. So the ratio has changed by a factor of three.

These factors multiply as you move along a line. We want distances along a journey in one direction to add. A logarithm turns those products into sums.

In the usual hyperbolic units, the distance from O to A is half the logarithm of three.

*Move A toward E. Let the far stretch shrink and the distance grow. Leave E hollow.*

There’s only a little space left in the drawing. There’s no last step in the world.

## Follow-up B · Why slide an arrow to the blank?

*Restore the full plane. Choose the diameter through A as horizontal. D’s diameter will be vertical. These orientations are for the drawing.*

Let’s go back to A and C. Earlier, one question separated them. Can we say exactly what that question measured?

Allow only questions whose names lie on the horizontal diameter, including its extension. A and C give identical answers. Both say yes only to B.

Now allow only questions on the vertical diameter and its extension. A says no to every one. C says yes only to D.

Can we move both points onto that vertical line while keeping these last answers?

*Ask for A’s replacement first. Highlight O. Then take the intersection of D’s column and the vertical axis. Call it N.*

O gives the same vertical answers as A. N gives the same vertical answers as C.

*Slide A to O and C to N together. The arrow from A to C becomes the arrow from O to N.*

We asked both ends to keep their answers to the same family of questions. One end landed on the blank.

That’s one of the simultaneous projections in the definition of **ActiveLink**. Here we can see it as moving an arrow without changing its displacement.

Now we can turn the whole story around. We started with a geometry and made a table. Suppose somebody gives us a table with no promise about its origin. Which rules for returning its answers are strong enough to force a geometry?

*Return to one yes at A against B and a question mark at B against A. This is the handoff to the entry-return proof.*

## Mathematical checks for the presenter

### What the audience is given

The thought experiment supplies an anonymous copy of the **entire** real affine plane with one binary relation. Names on the two axes are identified. We promise the table was generated, in hidden coordinates, by

$$
Q(p,q)\quad\Longleftrightarrow\quad p\cdot q=1.
$$

The reconstruction uses the pattern of answers, equality of names, and quantification over the full domain. The coordinates below verify it. The promise is substantial. A finite window, an arbitrary infinite table, and a table on the open disk alone do not have this guarantee. With only interior points every entry would be no. Absence over the full table is a mathematical condition, not a finite search protocol.

Use $O=(0,0)$, $A=(1/2,0)$, $B=(2,0)$, $C=(1/2,1/2)$ and $D=(0,2)$. In the first four-name table even replacing $C$ by $(1/2,1)$ leaves all sixteen cells unchanged, while moving C outside the circle. This fragment cannot determine even the inside/outside classification. The displayed D column is a witness to the difference between A and the original C.

The ruler is used only to **encode** the picture. For the tangent construction take a point of tangency T. The radius OT is perpendicular to BT, so $T\cdot(B-T)=0$ and $T\cdot B=1$. Both tangent points lie on the line obtained by the reciprocal rule. See [Felikson, Figure 51 and the polarity construction](https://www.maths.dur.ac.uk/users/anna.felikson/Geometry/Geometry25/notes.pdf#page=65).

### Why the tests work

* For $p\ne O$, $p/(p\cdot p)$ contacts $p$. Only O is blank. A nonempty column $q$ is the line $L_q=\{p:Q(p,q)\}$. Every affine line avoiding O has an equation $ax+by=c$ with $c\ne0$, hence is exactly $L_{(a/c,b/c)}$. This normalization is unique, so distinct points have distinct complete rows in this model. Consequently the construction is invariant under simultaneous renaming of rows and columns.
* The diagonal $S=\{u:Q(u,u)\}$ is the unit circle. A nonempty column $q$ lies at Euclidean distance $1/\lVert q\rVert$ from O, so it hits $S$ zero, one or two times as $\lVert q\rVert$ is less than, equal to or greater than one. At $q=O$ the column is empty. Thus $I=\{q:\nexists u\in S,\ Q(u,q)\}$ is precisely the open disk.
* For a nonblank $k$, recover the missing affine line with the existing [direction definition](../../Directions.lean#L8).

$$
A_k=\{x:\operatorname{Row}(x,k)\ \lor\ \neg\exists t,\ Q(k,t)\land Q(x,t)\}.
$$

If $x$ and $k$ are independent, the two equations for $t$ have a unique common solution. If $x=\lambda k$ with $\lambda\ne1$, they cannot both equal one. Equality of rows adds $k$ back. Hence $A_k=\mathbb R k$. The case $k=O$ would give the entire plane and is excluded. Distinct points on $L_B$ have a common yes, so its rim hits $U,V=(1/2,\pm\sqrt3/2)$ determine distinct diameters. Each meets $L_B$ only at its named boundary point. Intersect all recovered affine lines with $I$ and discard empty intersections to obtain the Klein lines. The claim about two parallels uses disjointness **inside** the disk.
* In follow-up A the incidence construction gives $J=W+P-U$ and $S=2P-U$. For chord fraction $t$ measured from U, doubling from U gives $2t$ and doubling from V gives $2t-1$. The inside test and endpoint equality decide which half to keep. Iteration determines the fraction to arbitrary precision. For $0<s<t<1$ the usual curvature $-1$ metric on this model is

$$
d(s,t)=\tfrac12\log\frac{t(1-s)}{s(1-t)}.
$$

The table gives the ratios. The choice of logarithmic distance with this scale is the conventional Klein metric. See [Anna Felikson, Geometry, §4.6, Klein model and Figure 52](https://www.maths.dur.ac.uk/users/anna.felikson/Geometry/Geometry25/notes.pdf#page=66). Reconstruction does not fix an external orientation, a page layout or a physical unit of length.
* For follow-up B choose $e=k=(0,1)$ and $f=(1,0)$. In [ActiveLink](../../profiles/RHViews.lean#L21), $Q(e,e)$ holds, $f$ is live but silent on $A_e$, and $k$ is active there. The two inputs $C,A$ agree along $f$. The outputs $N=(0,1/2),O$ lie on $A_e$ and preserve the respective readings along $k$. Thus $(C,A)$ projects to $(N,O)$. This verifies one allowed move. The [real-plane argument](../../opposed/REAL-PLANE.md#links-reproduce-every-contact) and [active version](../../directional/README.md#why-the-second-equality-matters) give the general displacement interpretation.

### Where the Lean argument begins

The real-plane construction is a paper example. Its dot product already makes contact symmetric. It satisfies entry return and fails the local return requirement, as seen by using $x=a=-e$ and $S=Q$ in the second test. These choices lie on the required axis. The failure would require a real scalar with $-s^2=1$ for a successful nonempty reader.

The [locked datum](../../polarization/RHPolarSelection.lean#L46) starts with a relation, a positive entry and two return equalities. The [general row proof](../RHRowMatching.lean#L14) derives symmetry and matching rows from entry return alone. The question of why reproduction should use this evaluation is still open. Keep these directions of reasoning separate in the narration.
