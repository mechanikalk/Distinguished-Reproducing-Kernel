# Stationary return in the joint C5–C7 argument

September 20, 2026. The author's proposed additional constraint is that the
total first variation of the returned kernel vanishes. The calculation below
uses this interpretation of “grad on the return”; it does not assume an
unspecified variational functional.

In real normed charts for states and returned kernels, let R_K(s) be the kernel
component of the actual whole-state action at fixed K. On an open reproductive
chart, exact return gives

\[
R_K(s)=K,\qquad D R_K(s)=0.
\]

This consequence of C1/C2 is now explicit in Lean, alongside the existing
pair derivative (0,Df_K). It does not require the produced-state derivative
to vanish, and it does not equate the successor with the input. Here
“stationary” describes the returned kernel component only. For any continuous
real-linear scalar readout of R_K on a real
Hilbert state chart, Lean also proves a literal zero-gradient statement.
These are variations of the return with respect to state; they do not assert
that K(z,w) is spatially constant.

## The coupled balance that is proved

Suppose the same return has a locally verified differentiable formula

\[
R_K(s)=G_K(h_K(s),p_K(s)),
\]

where the proposed horizontal and phase variables may belong to different
spaces. The chain rule and stationarity then give, for every chart variation v,

\[
\underbrace{DG_K(Dh_Kv,0)}_{\text{horizontal contribution}}
+\underbrace{DG_K(0,Dp_Kv)}_{\text{phase contribution}}=0.
\]

Both terms lie in the returned-kernel space, so this equation never equates a
horizontal vector with a real vertical vector. A nonzero phase contribution
forces a nonzero horizontal contribution. Nonzero phase motion by itself
does not prove that its image under DG_K is nonzero.

`branch_balance` obtains stationarity from the reproductive branch, then
proves this equation for the verified joint formula. It does not take the
balance equation or a separate scalar defect as an assumption.

The joint problem therefore uses C5–C7 **together with** this stationary-return
equation. As it already follows from exact return, stationarity is a derived
constraint available in that problem, not an independent selection axiom.
It can be used to test an explicit proposed response construction.

## What this closes, and what is still open

The first-order cancellation is proved once the actual response formula is
identified. To complete the full-datum derivation, the construction must still
identify h_K, p_K and G_K intrinsically, establish the required nonzero
contributions, and justify that they account for all admitted response in the
sense of C7. The chain-rule theorem does not prove their ranks or exclude
directions invisible to the return derivative. Taking C7 as an assumption
permits its use; it does not derive C7 from the datum.

There is also a checked converse for the kernel component. If DR_K=0
**throughout a connected open chart**, and one point a has R_K(a)=K, then
R_K(s)=K throughout that chart. The exact anchor is a known value, not a
rescaling: without it, stationarity would also allow a constant cK. A zero
derivative at just one point does not supply the same conclusion.

With a well-defined admitted domain, that global stationarity and exact
anchor, and renewed admission of the produced states, Lean constructs a
`ReproductiveBranch`. This closes reproduction at the structural interface
under those explicit inputs. It does not supply intrinsic generation, the
maintained measure, or C5–C7 necessity, and thus does not yet establish full
DRK existence or CH² uniqueness.

The Euler identity is a separate phase-return statement. The subsequent
[quadratic-return formalization](quadratic-return.md) now proves it from the
later working manuscript's quadratic periodic premises, together with the
generated complex structure and least positive period. Stationarity alone
does not supply those premises.

Implementation: [ReturnBalance.lean](../../Drk/Papers/DistinguishedReproducingKernel/ReturnBalance.lean).
The [checks](../../checks/ReturnBalanceChecks.lean) exercise nonlinear cancelling
contributions, a recovered structural branch, a zero-gradient scalar readout,
a constant wrong return, and a stationary point with nonconstant nearby return.
These examples test the calculus implications, not full DRK realizations.
