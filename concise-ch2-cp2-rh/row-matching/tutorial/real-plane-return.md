# Can this world reproduce its own answers?

*A continuation of [Can a table remember a world?](klein-reconstruction.md). Use the full real plane and its contact table throughout. Italics give the visual cues. The rim and exterior remain available for asking questions.*

## 1. Give the table a job

*Bring back the disk. Mark the ends of the horizontal diameter F and E. Put O at the center. Keep the table alongside the picture.*

We took away the picture, and we got it back. But who did the rebuilding?

We did.

This time, let’s give the table a job. We’ll ask it to get an answer back by following a particular route through its own relationships. Then we’ll compare what comes back with the answer we started with.

There are two tests. In the first, we send a single question on a round trip. In the second, we ask whether one and the same route can handle a whole family of questions.

And the question that breaks this world is almost embarrassingly simple.

*Light up F on the rim, then the entry at F against F. Leave the circle filled.*

Does this point say yes to itself?

## 2. The first test works

*Show A halfway from O to E, C directly above A, and N directly above O. Show B on the same ray as E, twice as far from O. B’s line passes through A and C.*

Let’s try a question we know. Does A say yes to B?

Yes. A lies on B’s line.

Pick C as our reference. Remember what happened when we kept just the vertical readings? A went to O. C went to N. The arrow from A to C became the arrow from O to N.

*Keep both arrows visible. A hand covers A’s label. Leave C and the arrow from O to N.*

Now I tell you the arrow ends at C, and I give you that same displacement. Where did it start?

*Pause. Slide the arrow back until its head lands on C.*

It could only have started at A.

The rule now asks the question in reverse. Does B say yes to A? B lies on A’s line, so yes. We got the original answer back.

Why does this work everywhere? Any displacement in this plane can be represented with its tail at O. With the head fixed, the displacement determines the tail. And the contact relation in this particular picture already goes both ways.

*Change the question from B to E. A misses E’s line, and E misses A’s. Leave both circles hollow.*

Even the no answers come back exactly.

## 3. The second test asks for one recipe

*Fix E. Keep the full horizontal line, including the part beyond the rim. Highlight a target x and slide the column marker a along this line.*

This time, I want to sit at E and get the answers I would have got at x.

You can pick a table T to help me. You know E and x when you pick it. But I get to choose which question I ask **after** you’ve picked it.

I even get to choose the middle table S. Both S and T must offer the same collections of complete rows and columns as the original table, direction by direction. There’s one special exception. T can also be completely blank.

*Put the direct question above the return route. Lock the two copies of T together before changing S or a.*

$$
\begin{array}{c}
\text{Direct}\qquad S(x,a)\\[3pt]
\text{Returned}\qquad \bigl(T\star(S\star T)\bigr)(E,a)
\end{array}
$$

Each star is our old row-matching trick. Read the row on the left. Find that whole row in Q. Take its name into the next table.

So we start at E. T hands us a name. S takes that name and hands us another. The very same T answers the question at the end.

Why use T twice? That’s the specific rule we’re testing. In a moment we’ll see exactly how much that choice costs us.

## 4. Could we just rearrange the rows?

*Focus on the horizontal line. Place the complete row of A at the label E in T.*

Suppose we borrow A’s row for E. A is halfway to E. Could we do that here and then do something completely different on the vertical line?

Let’s try. Call the top point of the circle G. Draw the line through E and G. Somewhere among our questions is a column that says yes to both. Call it J.

*Show the column J in Q. Mark the two yeses. In T, move that same complete column out along its own axis.*

T has to contain that whole column somewhere on J’s axis. Its yes at E has to agree with the row we just borrowed from A. That forces the column twice as far out.

Now look at its other yes, at G. For that one to survive, G must borrow the row halfway along **its** axis too.

*Repeat with two other points on different axes. Join two points on the same axis by using a third point off it.*

Every pair of independent directions has this kind of shared question. And if two points are on the same axis, a third direction connects them.

So a choice we made at one point has spread to every nonzero point. There’s just one signed scale factor for the whole table.

## 5. A successful return

*Label the midpoint of O and A with P. Keep E, A and P visible. Set T to halve. Set S to Q.*

Let’s try to get the answers at P, a quarter of the way out from O to E.

Start at E. Our first use of T gives us A. The middle table is Q itself. When we look up a row of Q in Q, its name stays put. The second use of T takes us from A to P.

$$
E\ \xrightarrow{T}\ A\ \xrightarrow{Q}\ A\ \xrightarrow{T}\ P.
$$

What if I change the middle table? Suppose it doubles instead. Now the trip goes from E to A, back out to E, and down to A again. And if we’d started at P and simply doubled, where would we have landed?

*Let the viewer answer. Align the two copies of A.*

Exactly the same place. In fact, whatever scale the middle table uses, halving before and after it has the same effect as starting a quarter of the way out. So the same T works for every allowed middle table and every question on this axis.

## 6. The one yes we can’t get back

*Move the target from P to the opposite rim point F. Set the middle table to Q. Highlight F’s tangent and the single yes at F against F.*

Remember the question we left on the screen?

Does F say yes to itself?

Of course. Its line is the tangent at F. And the only place that tangent meets our horizontal axis is F itself.

So if we want to get that particular yes back, we have to land exactly at F.

Can you get there from E?

*Flip the point across O. Hold it at F.*

Easy. One flip.

*Pause, then use the same flip again.*

And now we’re back at E.

Maybe we chose the wrong scale. Try a positive one. Both steps keep us on the right. Try any negative one. The first step takes us to the left. The second brings us back to the right.

*As the viewer tries different moves, keep the question fixed at F.*

$$
E\ \longmapsto\ sE\ \longmapsto\ s^2E.
$$

To finish at F, we’d need a real number whose square is minus one. And the completely blank table can’t return a yes at all.

One question has defeated every possible choice of T.

## 7. What about two quarter-turns?

*Rotate E to G, then G to F. Let the viewer see the apparent solution before highlighting the horizontal axis.*

Two quarter-turns do work in the drawing. So why didn’t we allow that?

Look where we landed after the first turn. G is on a different axis. T has to find its replacement for E on E’s own axis.

That’s the obstruction. This plane can turn an arrow through a right angle. It can’t make that turn **within one real direction**.

*Keep the horizontal axis lit. Put a question mark between E and F.*

What would a direction have to be like for a quarter-turn to stay inside it?

## Mathematical checks for the presenter

### Where the two requirements enter

The [current Lean input](../../polarization/RHPolarSelection.lean#L46) takes a positive entry, entry return for every probe, and local return for each self-contacting E and each x in its direction. For fixed E and x it requires **one** T, either admissible or empty, before quantifying over admissible S and columns a in that direction. The [definitions of SameViews, ActiveLink and ReadThrough](../../profiles/RHViews.lean#L15) use the full relation. The drawing uses the affine axis, including the two rim points. Those points are available as names even though the open Klein disk excludes them.

For the real model $Q(p,q)\iff p\cdot q=1$, the [real-plane argument](../../opposed/REAL-PLANE.md#links-reproduce-every-contact) with the [active projections](../../directional/README.md#why-the-second-equality-matters) gives

$$
(u,k)\simeq(d,O)\simeq(u,z)
\quad\Longleftrightarrow\quad u-k=d=u-z.
$$

In particular $z=k$, all pairs have such a representative, and $Q(t,z)$ agrees with $Q(k,t)$ by symmetry. The spoken example has $u=C,\ k=A,\ t=B,\ d=N$. One allowed simultaneous projection realizes that example. General pairs can require a chain of projections. The general real-plane argument is a paper calculation outside Lean.

### Why the scale is forced

The [directional row and column matches](../../profiles/RHReadingFamily.lean#L17) give, for a nonempty admissible T and nonzero p and q,

$$
T(p,q)=Q(s_p p,q)=Q(p,t_q q).
$$

Here equality means equivalence of answers. Each row can be matched on its own direction because it is visible there. The same argument works for columns. A live row cannot turn blank since every Q-column occurs somewhere in T. Likewise every live column remains live. Thus both factors are nonzero. The origin remains blank by the same coverage of columns and rows.

Take independent p and r. Choose the common Q-column j with $p\cdot j=r\cdot j=1$. By SameViews that column occurs in T at a name $c j$. To see that the name stays on this axis, note that the full columns in the two tables cover each other, so equality of rows and existence of a shared positive column are preserved. Thus the tables have the same directions. The transposed argument handles column directions. The two yeses force $s_p c=1=s_r c$. For collinear nonzero names, compare each with a third independent name. Hence a single nonzero real s works everywhere. In the example $E=(1,0), G=(0,1), J=(1,1)$ and $s_E=1/2$ force $c=2$ and $s_G=1/2$.

Conversely, $T_s(p,q)=Q(sp,q)=Q(p,sq)$ is admissible for each nonzero s. Multiplication by s permutes each full axis and therefore all row and column patterns within it. The **location** in T of a given Q-column j is $j/s$. The Q-column **matched by** T-column q is $sq$. These two descriptions are inverse.

### Exactly what succeeds and fails

Write $S=T_r$ with $r\ne0$. Full Q-rows distinguish points here, and the [star operation](../../profiles/RHViews.lean#L29) gives

$$
\bigl(T_s\star(S\star T_s)\bigr)(E,a)=Q(srsE,a)=S(s^2E,a).
$$

Thus $x=\lambda E$ with $\lambda>0$ works by taking $s=\sqrt{\lambda}$. At $x=O$ all direct answers are no and the empty T works. For $\lambda<0$ take $S=Q$ and $a=E/\lambda$. The direct answer is yes, so the returned answer would require $s^2=\lambda$. The entire negative half-axis fails.

In particular $x=a=F=-E$ is already a counterexample with all arguments on the required axis. One use of $T_{-1}$ would work for the flip. Two different outside tables could also do it, for example $T_{-1}$ and $Q$. The obstruction comes from requiring the same table on both sides. The calculation does not establish that informal reproduction demands this factorization, or that the complex plane is the only possible repair.
