# When a nonblank row has a contact

These three modules extend the [polarization calculation](../polarization/README.md). They are separate from its archived kernel replay. The twelve theorems were compiled serially with empty axiom reports. Their verification uses the same guarded Lean executable and the existing compiled modules.

Under the weaker entry equations with one contact, [row classification is equivalent to stability of row inhabitation](RHSupportDecide.lean#L67).

$$
(\forall x,\;(\exists t,\ Q(x,t))\lor\neg(\exists t,\ Q(x,t)))
\iff
(\forall x,\;\neg\neg(\exists t,\ Q(x,t))\to\exists t,\ Q(x,t)).
$$

The forward implication is immediate. For the [reverse implication](RHSupportDecide.lean#L45) it suffices that each nonblank point on a unit direction have a contact. Subtracting perpendicular units gives a [nonblank nonunit](RHSupportDiagonal.lean#L38). Its comparison action supplies a nonunit on every axis. This makes it possible to [compare $x-e$ with $-e$](RHSupportAxis.lean#L88) after first comparing $x$ with $e$. The comparison detects exactly when $x$ is blank.

The weaker equations have yet to supply the contact witness from double negation alone. None of these results is an input to the RH calculations.
