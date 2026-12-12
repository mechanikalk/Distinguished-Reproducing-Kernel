# Recursive calculation for the section-state construction

September 20, 2026. The requested next step was to calculate the recursive
constraints of a source construction, rather than assume that every extra
direction eventually fails. This calculation is now in
[SectionRecursion.lean](../../Drk/Papers/DistinguishedReproducingKernel/SectionRecursion.lean).
**The section-state construction does not obtain exhaustion by repeating its
return.** Its admitted variations are fixed, so every later coupled test
repeats the initial test. Full C5–C7 necessity remains open.

## Source formula and scope

The later working supplements
[generated operators](../../../papers/no-free-parameters/tex/generated-operators.tex),
[section states](../../../papers/no-free-parameters/tex/section-state-candidate.tex)
and [paired sections](../../../papers/no-free-parameters/tex/paired-section-response.tex)
give the explicit action

\[
\Sigma_a=(K,a),\qquad
T_K^{\rm sec}(\Sigma_a)=(\mathcal C_K,\Sigma_{P_Ka}),\qquad
\mathcal C_K=K,\qquad P_K^2=P_K.
\]

The composition integral for \(\mathcal C_K\) uses the fixed kernel and
measure and is independent of a. Lean calculates the consequences of this
action formula and idempotence in the coefficient chart; it does not newly
formalize the manifold integral defining this particular projection. The
carried K is fixed and suppressed in that chart. The frozen published intake
and parent manuscripts are unchanged.

“Projection” here refers to the idempotent section update P_K²=P_K. Its
kernel return is exact K with the fixed measure, as required by non-projective
reproduction in the kernel-normalization sense.

The supplements leave identification with the full intrinsically generated
whole-state action and admission unresolved. This is a result about that
proposed construction, not a DRK counterexample or a disproof of CH² selection.

## Both directions of reproduction

For any idempotent update f, Lean proves

\[
f(D)=D\quad\Longleftrightarrow\quad D\subseteq\operatorname{Fix}(f).
\]

The left side includes both forward closure and predecessors. If a=f(b),
then f(a)=f²(b)=f(b)=a. Conversely, each fixed state supplies its own predecessor
and successor. Proper carriage must still be checked by the construction;
this identity alone does not choose D.

For this idempotent section update, every admitted history is consequently
constant: aₙ=a₀. This uses P_K²=P_K in addition to predecessors; exact K
return alone does not make the history constant.
This does **not** imply a zero response. For a differentiable admitted curve
γ, f∘γ=γ near zero, hence Dfₐv=v and Jₙv=v for every n, where v=γ′(0).
This is proved without assuming D is open in the ambient coefficient space.
The ambient derivative is P_K; its restriction to admitted variations is the
identity. Their norms and nonzero responses are preserved at every return.

## The calculated joint constraints

Let B(a,v) be any fixed, state-dependent test of the transported variation,
including the sum of horizontal and real-phase contributions. Lean proves

\[
B(a_n,J_nv)=B(a_0,v),\qquad
(\exists n:\ B(a_n,J_nv)\ne0)\ \Longleftrightarrow\ B(a_0,v)\ne0.
\]

If the two contributions initially balance on an admitted variation, they
keep that balance. A later event cannot add a failure for this action. This
uses their joint test, with no independence assumption about C5–C7.

The complete ambient linear intersection is also calculated. For any family
of linear tests C and any admitted a,

\[
\mathcal V_\infty(a)=\ker C_a\ \cap\ \ker(C_aP_K).
\]

The first term is the n=0 test; every n≥1 gives the second. On an admitted
variation P_Kv=v, they coincide. For the **actual returned-kernel derivative**,
Cₐ=0 everywhere, so this intersection is the entire ambient coefficient
space. This concerns the kernel-return test only; it does not grant admission
or proper carriage to every ambient direction.

The paired-section update is P_K⊕P_K, also idempotent, so the same result
applies. Its relative-overlap and contact-fiber calculations distinguish
responses, but recursive application of this update does not identify a
contact fiber with the complete admitted boundary response.

## Remaining derivation

The following audits an optional sufficient route. Failure to establish future
detection does not require changing the action or removing state content.
The [produced-response result](produced-response.md) keeps that content and
proves its admission through recursion with exact K return.

The future-detection premise in `RecursiveJoint.joint_consequences_of_recursion`
is **not discharged** by this construction. On its admitted variations it
reduces to local exclusion. Appending the quadratic/Euler identities does
not change the calculation: their scalar action still needs identification
with the complete response.

Co-generation and proper carriage must determine the complete admitted family
and its horizontal/real-phase coupling, while distinguishing the boundary
response from other content retained in Σ′. Additional state directions need
not be excluded merely because they survive. Any claimed obstruction must
be shown to lie in the relevant unabsorbed boundary response or to violate
exact K return or renewed admission. Choosing a contact fiber or cyclic channel
as D without deriving it would assume a restriction. No extra C7 premise has
been inserted.

## Verification

[SectionRecursionChecks.lean](../../checks/SectionRecursionChecks.lean) tests
the proper projection (x,y)↦(x,0) on a lower-dimensional admitted domain.
Its transverse ambient response is killed while an admitted velocity survives
every iterate. A separate test C(x,y)=x+y checks the two-kernel formula:
its recursive ambient intersection is zero. The actual returned-kernel test
instead has the full ambient intersection. These are calculus regressions,
not full DRK realizations.

Fourteen theorem dependency reports are included in the standard check script.
The proofs use no custom axioms or placeholders.
