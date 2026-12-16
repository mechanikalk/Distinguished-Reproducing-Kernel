# Quadratic return, Euler half-return, and C7

September 20, 2026. Formalization requested by the author after identifying
the quadratic-return argument in the later FPL working manuscript.

Source: the parent project's [working FPL manuscript](../../../papers/no-free-parameters/tex/no-free-parameters-hybrid.tex),
“Quadratic return and complete horizontal exhaustion”: the **Joint scalar and
horizontal restriction** theorem and **The exact half-return** corollary.
This develops that later argument in new v2 Lean modules. The frozen published
v6 intake is preserved, and the parent Lean files are not imported.

## Explicit premises

The scalar return algebra A is a finite-dimensional real commutative normed
algebra, with a complete normed topology for its exponential. Its generator Q
satisfies

\[
A=\mathbb R[Q],\qquad \dim_{\mathbb R}A=2,\qquad
\exp(\tau Q)=1\quad\text{for some }\tau>0.
\]

These are the working paper's quadratic periodic-return premises. The proof
derives the quadratic relation from generation and dimension; it does not
assume that Q already squares to a negative scalar. Nonconstant return follows
from the resulting flow, so a separate nonconstancy hypothesis is unnecessary.

For the horizontal conclusion, E is a unital A-module and the C7 input is

\[
u\ne0,\qquad E=A u:
\quad\forall v\in E,\ \exists a\in A,\ a u=v.
\]

This is exhaustion of the whole response module. No dimension or complex
scalar structure on E is supplied as a premise.

## Checked conclusions

Lean constructs a positive frequency ω and a real algebra isomorphism
e:A→ℂ with e(Q)=iω. It then proves

\[
Q^2=-\omega^2 1,\qquad J=\omega^{-1}Q,\qquad J^2=-1,
\]

\[
\exp(tQ)=\cos(t\omega)1+\sin(t\omega)J,
\]

\[
\exp((\pi/\omega)Q)+1=0,\qquad \exp(\pi J)+1=0.
\]

The exponential here is mathlib's convergent algebra exponential. The proof
identifies all return times by tω=2πn, n∈ℤ, proves periodicity with period
2π/ω, and proves that every positive return time is at least 2π/ω.

Complex scalars on E are defined by c·v=e⁻¹(c)·v, using the same A-action.
`complex_action_extends_real` proves compatibility with an existing real
action whenever it already satisfies the scalar-tower compatibility with A.
Cyclic exhaustion produces an actual complex linear equivalence ℂ≃E, hence
dim_ℂ E=1. The conditional geometric count dim_ℂ E=n−1 then yields n=2.

The combined theorem is `joint_scalar_horizontal_restriction`. It derives
the complex algebra, quadratic identities, both Euler formulas, and the
horizontal dimension from the displayed joint premises.

## How the scalar classification is proved

Generation and dimension make 1,Q a basis, so Q²=a1+bQ. Lean constructs its
quadratic-algebra presentation and characters at roots of that relation.
Under a real character, periodic return forces exp(τr)=1, hence r=0.
If the discriminant were nonnegative, both real roots would vanish. That
would make Q square-zero, whose exponential is exactly 1+τQ; its nonzero
generator cannot have a positive return. Thus the discriminant is negative.

A complex character at the upper nonreal root carries the period equation
to the usual complex exponential. Taking its norm forces the root's real
part to vanish. Consequently b=0 and a<0. The constructed character is an
algebra isomorphism and sends Q to i√(−a). This establishes the complex
structure rather than supplying it in a response-data field.

## Joint metric follow-up

The [joint datum-results argument](joint-datum-results.md) strengthens this
route: metric preservation and nonzero response derive the positive period,
and the actual-action channel criterion derives complete cyclic exhaustion.
Those two statements are conclusions of the new theorem. Quadratic generation,
the intrinsic response/flow identification and channel containment remain
construction obligations; full C5–C7 necessity is still open.

## Remaining datum obligation

The working paper's conditional scalar theorem and Euler corollary are now
formalized. The stronger follow-up derives periodicity and cyclic exhaustion under
explicit joint construction conditions. Obtaining those remaining conditions
from the full DRK datum is open. They may be
derived jointly using C1–C7 and the earlier Lean results; independence is not
required. Identification of this action with the whole-state return and the
geometric response count also remains necessary for full DRK/CH² selection.

Implementation:
[QuadraticReturn.lean](../../Drk/Papers/NoFreeParameters/QuadraticReturn.lean),
[QuadraticEuler.lean](../../Drk/Papers/NoFreeParameters/QuadraticEuler.lean).
The [checks](../../checks/QuadraticReturnChecks.lean) exercise Q=2i, including
its period π and half-return π/2; exclude the real split generator (1,−1);
and show that scalar motion of (1,0) cannot exhaust ℂ². These are scalar and
module examples, not full DRK realizations.
