# Recursive reproduction and the joint response

September 20, 2026. Author correction: both feedback of the produced whole
state into reproduction and the mutual constraints within each return must
participate in the same argument.

**September 21 correction:** [actual pair/state response](produced-response.md)
is now proved through the recursive history without channel or future-detection
hypotheses. Extra content can remain in Σ′. The exhaustion criterion below is
an optional sufficient lemma, not a condition that all DRK realizations must
satisfy and not a requirement to reject every off-channel state variation.

The preceding joint theorem used the reproductive branch mainly to obtain a
local zero derivative. It did not propagate the coupled response calculation
through the branch. The existing finite-history theorem alone did not fill
that gap. The new development connects those two parts.

Implementation:
[RecursiveResponse.lean](../../Drk/Papers/DistinguishedReproducingKernel/RecursiveResponse.lean)
and [RecursiveJoint.lean](../../Drk/Papers/NoFreeParameters/RecursiveJoint.lean).

**Calculated follow-up:** the [section-state calculation](section-recursion-calculation.md)
now evaluates this route for the source's explicit projection action. Prior
production together with that update's idempotence fixes its admitted states, and all admitted variations are
transported unchanged. Its coupled tests repeat their initial values; the
future-detection premise below is not discharged by that construction.

The subsequent [joint gap audit](joint-gap-audit.md) proves that future
detection is equivalent to cyclicity under the other theorem premises. An
explicit changing-state example retains an extra direction even with the
actual Euler half-return and nonzero balance at every event. The pair response
is (0,-v), so the extra direction belongs to Σ′ with no K variation. The example
limits whole-chart cyclicity claims; it does not identify that chart with C7's
boundary response or establish an obstruction to the datum.

## One recursive datum

Write f for the actual produced-state component of the fixed proposal P.
From prior production and renewed admission, Lean proves

\[
f(D)=D,\qquad \Sigma_n=f^n(\Sigma_0),\qquad
P(\Sigma_n)=(K,\Sigma_{n+1}),\qquad \Sigma_n\in D.
\]

The output is therefore a new input for the **same** proposal and admitted
domain. This is not a procedure that first stipulates an initial state and
then grants admission to whatever it produces. The maintained K is the same
throughout; `Σₙ₊₁ = Σₙ` is not required. The equality f(D)=D is setwise,
not a statement that f fixes each state. Mandatory inequality is not
established either. Its metric and measure, when identified by the construction, must
be used throughout as well.

The response is differentiated through that actual feedback:

\[
J_0=I,\qquad J_{n+1}=Df_{\Sigma_n}J_n,
\qquad J_n=D(f^n)_{\Sigma_0}.
\]

The response factor is evaluated at the produced state. It is generally not
\((Df_{\Sigma_0})^n\). The chain rule and the composition law for splitting a
history are proved. Preservation of the local response metric at admitted
states gives \(\|J_nv\|=\|v\|\), so an initially nonzero response cannot
be removed by a later projection.

## Coupled balance survives only on recursively admissible variations

An admitted first variation is defined by a differentiable curve γ of admitted
whole states, with γ(0)=Σ and γ′(0)=v. Reproduction transports this actual curve
to fⁿ∘γ, with velocity Jₙv. No assumption that D is open in the ambient state
space is needed.

For a verified formula for the returned kernel,

\[
\operatorname{return}(\Sigma)=F(h(\Sigma),p(\Sigma)),
\]

where p is the real phase and h is the distinct horizontal component, exact
recursive reproduction requires, at **every** n,

\[
DF_{\Sigma_n}(Dh_{\Sigma_n}J_nv,0)
+
DF_{\Sigma_n}(0,Dp_{\Sigma_n}J_nv)=0.
\]

The derivative families must be verified derivatives of the same horizontal
map, phase map and joint return formula. Their values can depend on the
produced state; they cannot be independently chosen anew at each event.

The two contributions must balance each other within a return, and that
balance must hold for the same transported variation at each subsequent
return. There is no freedom to reset v or to replace the operator, kernel,
metric or coupling when testing a later event. Within a balanced return,
one contribution is nonzero exactly when the other is nonzero. This does
not identify the horizontal space with the real phase line.

## The recursive exhaustion criterion

Let Cₙ denote the coupled return derivative at Σₙ. Lean defines the full
linear constraint space at the initial state as

\[
\mathcal V_\infty(\Sigma_0)
 =\bigcap_{n\ge0}\ker(C_nJ_n).
\]

Every actual admitted variation belongs to this intersection. A direction
that satisfies C₀v=0 but violates a later CₙJₙv=0 is excluded **at the original
state**. The converse is not assumed: surviving all these first-order tests
alone does not construct an admitted curve or a full DRK realization.

For a generated channel L contained in the complete admitted first-response
space V, the new theorem proves V=L if every v∈V outside L would violate
some later coupled return. It assumes neither one-step channel containment
nor a rank bound nor cyclic exhaustion. This is a recursive route to the
exhaustion result, and permits the C5–C7 restrictions to work together across
the entire reproduced history.

`RecursiveJoint.joint_consequences_of_recursion` connects this route to the
existing quadratic/metric argument. Cyclic exhaustion is obtained by recursive
consistency; the same generated scalar action then supplies the complex line,
quadratic identities, Euler half-return and least positive scalar period.
The scalar period does not imply periodicity of the whole produced history.

## Scope of the optional exhaustion criterion

The next construction calculation is joint and recursive: identify the
intrinsic whole-state action and its horizontal/phase coupling, then determine
which variations survive **all** of its reproduced return constraints. A
failure of C5, C6 or C7 may manifest through its effect on another requirement
or through failure of a later reproduction. They need not be proved by
independent, isolated tests.

The current Lean code does not yet calculate that intersection for a full
intrinsically generated DRK realization, establish its quadratic generator,
or prove vertical exhaustion. Future detection is an optional sufficient
hypothesis of this lemma, not a calculation every datum proof must supply
or a rule declaring off-channel state responses invalid. Arbitrary structural examples remain tests of these
implications, not DRK counterexamples or existence proofs.

## Checks

The tests include a two-state recursive example with f(x)=1−x and returned
kernel formula g(x)=1+x³−x². Both admitted states 0 and 1 return K=1, and the
update preserves distances. At 0, g′(0)=0, so every direction passes the first
linear test. At the next state, g′(1)=1 and the transported unit variation is
−1: the next constraint fails. Lean proves that the original unit variation
cannot be an admitted variation. The same test is checked through the coupled
formula h=x+x³, p=x+x² and F(h,p)=1+h−p. At the initial state
the contributions are +1 and −1, so both are nonzero and balance. At the next
state they are −4 and +3, which fail to balance.

A separate nonlinear test uses f(x)=x² at 2: the true two-step response is
8·4=32, whereas freezing the original derivative gives 4·4=16. A scalar test
also exercises the integration with the quadratic/Euler theorem.
