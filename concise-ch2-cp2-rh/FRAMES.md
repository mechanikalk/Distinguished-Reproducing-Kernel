# Exact return of the frame and its sections

Start with an anchor \(u\) of length one and a scalar \(\delta\) of norm one. Keep \(\delta\) fixed. The [return theorem](RHFrameReturn.lean#L72) constructs the comparison tables, solves the frame equations for every such input and records the laws on those same tables. It has just the contact datum as a proposition input. The [model](RHFrameReturn.lean#L80) has no inputs. In particular, the unit itself supplies both an anchor and a phase.

## One moving frame

Let \([x,y]\) denote the alternating determinant on the recovered two-coordinate plane, and let \(\langle x,y\rangle\) be the pairing linear in the first slot. The [companion calculation](RHCarriedFrame.lean#L24) solves
\[
  \langle u,v\rangle=0,\qquad [u,v]=\delta .
\]
It proves that \(v\) has length one and is unique up to equality of contact rows. The determinant functional \(x\mapsto[x,u]\) first supplies a perpendicular vector \(j\) with \([j,u]=1\). Taking \(v=-\delta j\) gives both equations. Two mixed readings against \(u,j\) suffice to determine a row.

There is a unique [comparison action](RHFrameAction.lean#L44) \(R\) taking \((u,v)\) to \((-v,u)\). Uniqueness means agreement on every pair of names. In coordinates relative to this frame, its action is
\[
                 R(a u+b v)=b u-a v .
\]
Both tables retain every label. The [next frame](RHCarriedFrame.lean#L56) has determinant \(\delta\). Starting with its first vector \(-v\), the same reconstruction returns the old \(u\) as companion. [Recomputing the action](RHFrameTurn.lean#L55) yields the original \(R\) on the whole plane. The definition of [one event](RHFrameEvent.lean#L25) contains no period condition.

| Event | Anchor | Companion | Section at \(z\) |
|---|---|---|---|
| 0 | \(u\) | \(v\) | \(F(z)\) |
| 1 | \(-v\) | \(u\) | \(F(R^{-1}z)\) |
| 2 | \(-u\) | \(-v\) | \(F(-z)\) |
| 3 | \(v\) | \(-u\) | \(F(Rz)\) |
| 4 | \(u\) | \(v\) | \(F(z)\) |

The [frame action squares to the additive opposite](RHFrameTurn.lean#L69). [Every nonzero row](RHFrameAdjoint.lean#L19) has first return at four. A particular section can have shorter period. The unit anchor ensures four distinct stages of a carried state.

The earlier [scalar quarter-turn](RHMotion.lean#L95) multiplies both coordinates by \(i\). The frame action carries a unit vector to a perpendicular one. Both operators act on both faces. Lean proves
\[
   \langle Rx,y\rangle+\langle x,Ry\rangle=0,
   \qquad H=iR,\quad H^2=I,\quad
   \langle Hx,y\rangle=\langle x,Hy\rangle .
\]
The [skew-adjoint law](RHFrameAdjoint.lean#L41) follows from comparison preservation and \(R^2=-I\). The [self-adjoint law](RHFrameAdjoint.lean#L56) holds for either choice of the scalar turn. The proof constructs the graph of \(H\) and its actions on both tables.

## What actually moves

A unit vector is on the boundary of the open ball. The [marker proof](RHFrameMarker.lean#L32) constructs an interior label \(x=a u\) with squared length \(1/2\). Its image \(y\) is perpendicular to it and stays in the ball. The section at \(x\) differs from the one at \(y\) on each face. The [two-point bound](BOUNDS.md) detects the difference using just the two labels.

On a face with table \(W\), [finite content](RHSectionSpan.lean#L26) starts with the columns \(z\mapsto W(z,t)\) and closes under scalar multiplication, addition and agreement at every evaluation. On the compact face the domain is the whole affine plane. On the partner face both the column label and the evaluation point must lie in the ball. [Every action preserves that domain](RHSectionValue.lean#L74). [Evaluation](RHSectionValue.lean#L25) gives one scalar on the domain and none outside it.

For a section \(F\) its successor \(G\) is determined by
\[
 G(Rz)=F(z),\qquad
 G(y)=\sum_j c_j W(y,Rt_j)\quad
 \text{when}\quad F(z)=\sum_j c_j W(z,t_j).
\]
The [column, scaling and addition proofs](RHSectionSpan.lean#L44) preserve the coefficients. The [inverse image construction](RHSectionSpan.lean#L91) proves independence of the finite presentation. It uses an existentially witnessed preimage, so an arbitrary family of sections can be carried without choosing a family of inverses.

[Matching powers](RHFrameEvent.lean#L57) start with one operator and one event and prepend one step to each together. [Induction](RHFrameEvent.lean#L71) relates every such event history to the corresponding power of the original operator. The [endpoint proof](RHFrameHistory.lean#L23) gives existence, admissibility and uniqueness up to rows and pointwise agreement at every positive length. [Four events](RHFrameHistory.lean#L76) restore all evaluations. [Opening those four events](RHEventCycle.lean#L41) exhibits three admitted intermediate states. The third is a predecessor of the initial state.

These statements concern the finite section span for any fixed index type. The extension to completed Hilbert spaces, integral reproduction and uniqueness as literal equality of functions are outside this proof. The four-step predecessor result concerns this family of states. It supplies no growth law for arbitrary histories.

## What fixes the scale

Write \(r=\langle x,x\rangle=\rho^2\) for squared radius. The [signed forms](RHShellRadius.lean#L21) give \(D_+=1+r\) and \(D_-=1-r\). Their sum is twice the recovered unit. This already [fixes a common multiplier](RHShellScale.lean#L30) of the two form diagonals. Equality of the two form diagonals is equivalent to the origin row. The compact diagonal ranges over all \(D_+\ge1\), and on the ball every \(0<D_-\le1\) occurs. The inequalities
\[
  1-\rho\le D_-\le2(1-\rho)
\]
give an [internal limit equivalence](RHShellLimit.lean#L65) for every family of ball points using the same index tails. The argument compares positive tolerances without selecting a sequence of representatives.

There is also a stronger [test directly on the raw kernel outputs](RHRawScale.lean#L98). If for any two affine points
\[
 K(y,y)=cK(x,x),\qquad L(y,y)=cL(x,x),
\]
then \(c=1\) and each diagonal is unchanged. Away from the pole their quotient is
\[
  K(x,x)/L(x,x)=(D_+D_-)^3=(1-r^2)^3.
\]
Equality of quotients fixes \(r\) by real cube injectivity and nonnegativity of the squared radius. Lean [clears the reciprocal](RHRawScale.lean#L22) and covers the pole separately using the totalized zero value. There is no claim of a genuine inverse at zero. This is an internal two-face scale result. An identification with the scale of a completed analytic zeta function remains open.

## Which points have the same diagonals

A [single equal diagonal on either table](RHFrameOrbit.lean#L21) is equivalent to equal squared radius and to a simultaneous comparison symmetry taking one point to the other. Any two nonzero points with the same squared radius extend to perpendicular frames with equal diagonals. Every vector has a [two-coordinate expansion](RHPlaneFrame.lean#L74), so matching those frames gives a total comparison action.

At the origin every action fixes the row. At any other point choose its perpendicular companion. Each action fixing the point has a [unique unit label](RHFrameStabilizer.lean#L55) on that companion. [Every unit occurs](RHFrameStabilizer.lean#L68), and [composition multiplies labels](RHFrameStabilizer.lean#L84). This gives the internal action and stabilizer law. No external Lie group or complete field identification enters the construction.
