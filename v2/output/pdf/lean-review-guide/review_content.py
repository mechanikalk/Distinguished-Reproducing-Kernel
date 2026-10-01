"""Human review cards. Mathematics is a transcription, not another Lean proof."""

CARDS = []

def card(title, refs, purpose, inputs, fol, proof, boundary, question):
    CARDS.append(dict(title=title, refs=refs, purpose=purpose, inputs=inputs,
                      fol=fol, proof=proof, boundary=boundary, question=question))

card('The datum and one exact kernel return',
[('Closure', 'ClosureProposal'), ('Closure', 'ExactReturn'), ('Closure', 'WellDefined'), ('Closure', 'exactReturn_wellDefined')],
r"""The proposal records one maintained kernel $K$, a proper-carriage relation, and a possibly undefined action. Proper carriage means $K\subsetneq\Sigma$: the kernel exists inside the whole state. Define exact kernel return here, once. Admission and continued reproduction are the domain requirements of Step 02.""",
r"""Kernel and state types, zero on kernels, a nonzero $K$, the carriage relation $C$, and the action. Write $O(\Sigma,K',\Sigma')$ for its output $(K',\Sigma')$. Write $R(\Sigma,\Sigma')$ for exact kernel return and $\operatorname{WD}$ for definedness. The pair exposes the return components; it does not put $K$ outside the state.""",
r"""\begin{gathered} K\ne0,\\
\forall \Sigma,\Sigma'\;\bigl(R(\Sigma,\Sigma')\leftrightarrow O(\Sigma,K,\Sigma')\bigr),\\
\forall \Sigma\;\bigl(\operatorname{WD}(\Sigma)\leftrightarrow\exists K'\exists \Sigma'\;O(\Sigma,K',\Sigma')\bigr).
\end{gathered}""",
r"""The nonzero condition is part of the proposal. The next two lines define exact return and definedness. An exact return supplies a defined output directly. Neither $\Sigma'=\Sigma$ nor $\Sigma'\ne\Sigma$ is required.""",
r"""One exact return does not establish a recursively admitted domain. Step 02 states that domain's requirements without repeating the output formula. Step 36 connects proper carriage to the kernel read from the actual state and its symmetry; Steps 26--28 supply the geometry bridges.""",
r"""Does this distinguish exact return of the internal kernel from possible evolution of the whole state?""")

card('The recursively admitted domain',
[('Closure', 'AdmittedDomain'), ('Closure', 'ReproductiveBranch'), ('Closure', 'recursiveClosure_iff')],
r"""These four clauses characterize a nonempty reproductive domain for the proposal in Step 01. They use its exact-return relation $R$ without restating it. The same admission predicate applies before and after each return.""",
r"""The proposal and a predicate $A$ on its whole states. Lean proves that the conjunction below is equivalent to an \texttt{AdmittedDomain} with this predicate and a \texttt{ReproductiveBranch}. This is a characterization; it does not assume that such a domain exists for every proposal.""",
r"""\begin{gathered}
\exists \Sigma\;A(\Sigma),\\
\forall \Sigma\;\bigl(A(\Sigma)\Rightarrow C(K,\Sigma)\bigr),\\
\forall \Sigma\;\bigl(A(\Sigma)\Rightarrow\exists \Sigma_{-}\,[A(\Sigma_{-})\land R(\Sigma_{-},\Sigma)]\bigr),\\
\forall \Sigma\;\bigl(A(\Sigma)\Rightarrow\exists \Sigma'\,[R(\Sigma,\Sigma')\land A(\Sigma')]\bigr).
\end{gathered}""",
r"""Unpacking a domain and branch gives these clauses. Conversely, the last clause supplies a defined action at every admitted state, so Lean reconstructs both structures without a separate definedness input. Carriage at both ends follows from admission. The whole successor may change.""",
r"""The weaker \texttt{AdmittedDomain} interface retains definedness for lemmas used before forward closure is known. It is derived when constructing the closed domain here. No analytic operator or candidate geometry is constructed by this logical equivalence.""",
r"""Do these four clauses capture the recursive datum, using the one return relation already defined?""")

card('Exact return excludes a changed representative',
[('Closure', 'Transition'), ('Closure', 'kernel_drift_excludes_transition'), ('Closure', 'reproduces_iff_output_admitted'), ('Closure', 'transition_output_unique')],
r"""These lemmas distinguish returning the maintained kernel from returning a different first component. They also keep the successor-admission requirement visible.""",
r"""The same proposal, admission predicate $A$, and exact-return relation $R$. A transition $\operatorname{Tr}$ is shorthand for an exact return between admitted endpoints; $\operatorname{Reproduces}(\Sigma)$ means an admitted transition exists from $\Sigma$.""",
r"""\begin{gathered}
\forall \Sigma,\Sigma'\;[\operatorname{Tr}(\Sigma,\Sigma')\leftrightarrow A(\Sigma)\land R(\Sigma,\Sigma')\land A(\Sigma')],\\
\forall \Sigma,K',\Sigma'\;[O(\Sigma,K',\Sigma')\land K'\ne K\Rightarrow\forall \Sigma''\;\neg\operatorname{Tr}(\Sigma,\Sigma'')],\\
\forall \Sigma,\Sigma'\;[A(\Sigma)\land R(\Sigma,\Sigma')\Rightarrow
(\operatorname{Reproduces}(\Sigma)\leftrightarrow A(\Sigma'))],\\
\forall \Sigma,\Sigma'_1,\Sigma'_2\;[\operatorname{Tr}(\Sigma,\Sigma'_1)\land\operatorname{Tr}(\Sigma,\Sigma'_2)\Rightarrow \Sigma'_1=\Sigma'_2].
\end{gathered}""",
r"""The same input has one action value. Its first component rules out kernel drift; its second component gives one successor. Line 03.4 compares two descriptions of that output, not the input with its successor. Both uniqueness proofs use the shared exact-return lemma. Determinism does not imply $\Sigma^{\prime}=\Sigma$.""",
r"""In a complex vector space, $K\ne0$ and $c\ne1$ imply $cK\ne K$, so the first implication excludes that return. This argument concerns exact representatives. It does not say that an idempotent operator and projective equivalence are the same concept.""",
r"""Is this the exact-return criterion we should use for every later defect calculation?""")

card('Histories and the actual recursive state map',
[('Closure', 'successor'), ('History', 'finite_prior_and_further_closure'), ('History', 'admitted_image_eq'), ('History', 'orbit_output')],
r"""The datum owns its successor: $\operatorname{next}(\Sigma)$ is the second component of its actual action. Write $\Sigma'=\operatorname{next}(\Sigma)$ and $\Sigma_n$ for the successive states. No separate evolution function is supplied.""",
r"""The same proposal, admitted domain and branch from Step 02: $A(\Sigma)$ is precisely that domain's \texttt{D.admitted} predicate. Set $\Sigma_0=\Sigma$ and $\Sigma_{n+1}=\operatorname{next}(\Sigma_n)$ using the actual update. The successor's zero fallback is only for undefined outputs; these results concern admitted states.""",
r"""\begin{gathered}
\forall \Sigma'\;\bigl[A(\Sigma')\leftrightarrow
\exists \Sigma\,[A(\Sigma)\land\operatorname{next}(\Sigma)=\Sigma']\bigr],\\
\forall \Sigma\;[A(\Sigma)\Rightarrow\forall n\in\mathbb N\;
(A(\Sigma_n)\land O(\Sigma_n,K,\Sigma_{n+1}))],\\
\forall m,n,\Sigma\;[A(\Sigma)\Rightarrow\exists \Sigma_{-},\Sigma_{+}\;
(\operatorname{Chain}_m(\Sigma_{-},\Sigma)\land\operatorname{Chain}_n(\Sigma,\Sigma_{+}))].
\end{gathered}""",
r"""An admitted state has an admitted predecessor, proving the forward implication in 04.1. Renewed admission proves the reverse implication. This unpacks the existing \texttt{admitted_image_eq} theorem using the same predicate, with no additional domain input. One induction supplies the actual recursive history used by response and internal-kernel proofs.""",
r"""These theorems allow evolving content and also allow fixed or periodic states. Arbitrarily long finite histories are proved; no strict-growth claim is made.""",
r"""Which later response calculations must be indexed by these actual updated states?""")

card('Admitted variations and recursive transport',
[('RecursiveResponse', 'AdmittedVariation'), ('RecursiveResponse', 'transport'), ('KernelGeometryBridge', 'actual_hasFDerivAt_of_twoTerm_action'), ('KernelGeometryBridge', 'admitted_variation_iterate_of_twoTerm_action')],
r"""A response direction is admitted when it is the velocity of a curve of admitted states. The derivative of the actual update transports that direction into an admitted direction at the successor. This is supporting machinery for Steps 06, 07 and 16; ordinary state recursion is already established in Step 04.""",
r"""A branch and the verified local output formula $O(x,K,(aI+bQ)x)$ near every admitted state, on the same state Hilbert space. The coefficients and continuous linear $Q$ belong to that formula. $\operatorname{Deriv}$ denotes a curve derivative; $\operatorname{FDeriv}(f,\Sigma,T)$ asserts that $T$ is the Fr\'echet derivative of $f$ at $\Sigma$.""",
r"""\begin{gathered}
\operatorname{AV}(\Sigma,v)\leftrightarrow A(\Sigma)\land\exists\gamma\;
[\gamma(0)=\Sigma\land\operatorname{Deriv}(\gamma,0,v)\\
\hfill{}\land\operatorname{Near}_0(A(\gamma(t)))],\\
\forall\Sigma\;[A(\Sigma)\Rightarrow
\operatorname{FDeriv}(\operatorname{next},\Sigma,aI+bQ)],\\
M_0(\Sigma)=I,\qquad M_{n+1}(\Sigma)=D\operatorname{next}(\Sigma_n)\,M_n(\Sigma),\\
\forall \Sigma,v,n\;[\operatorname{AV}(\Sigma,v)\Rightarrow
\operatorname{AV}(\Sigma_n,M_n(\Sigma)v)].
\end{gathered}""",
r"""Differentiate the verified local linear formula, then pass that derivative to the existing recursive chain-rule theorem.""",
r"""Neither differentiability nor scalar conclusions is supplied separately. The local formula still needs justification for the intended realization; it has not been derived from abstract recursive closure alone.""",
r"""Does the constructed solution establish this local formula for its actual successor?""")

card('The whole produced response is retained',
[('ProducedResponse', 'pair_responseSet_eq'), ('ProducedResponse', 'recursive_pair_response_mem')],
r"""The derivative of the returned pair separates a zero kernel component from the possibly nonzero successor-state component. The second component is retained in the next admitted state.""",
r"""The branch, actual produced-state map, and admitted curves. The iterated statement consumes differentiability of $\operatorname{next}$, supplied by Step 05 for the verified local return formula.""",
r"""\begin{gathered}
\forall \Sigma\;\operatorname{Resp}_{\mathrm{pair}}(\Sigma)
=\{(0,w):w\in\operatorname{Resp}_{\operatorname{next}}(\Sigma)\},\\
\forall \Sigma,v,n\;[\operatorname{AV}(\Sigma,v)\Rightarrow\\
 (0,M_{n+1}(\Sigma)v)\in\operatorname{Resp}_{\mathrm{pair}}(\Sigma_n)
\land\operatorname{AV}(\Sigma_{n+1},M_{n+1}(\Sigma)v)].
\end{gathered}""",
r"""Along an admitted curve only the first component is constantly $K$. The second component has the actual derivative of $\operatorname{next}$. Neither a zero state derivative nor equality of successive states follows.""",
r"""This is response retained in $\Sigma'$. It places no rank, cyclicity or single-line restriction on that response. Equality of a chosen boundary space with an absorber is a different assertion in the C7 route, not the meaning of retaining the produced response.""",
r"""Does any later step restrict the retained response beyond its renewed admission?""")

card('Stationary kernel return and response balance',
[('ReturnBalance', 'return_hasGradientAt_zero'), ('ReturnBalance', 'stationary_balance'), ('RecursiveResponse', 'recursive_balance')],
r"""Exact return makes the kernel component stationary under admitted variation. If the returned kernel has a verified joint expression in horizontal and phase variables, its two derivative contributions must sum to zero.""",
r"""A differentiable formula $R(\Sigma)=J(h(\Sigma),p(\Sigma))$ for the returned kernel. Ambient zero-gradient results use a neighborhood of exact return; the recursive curve theorem only needs the formula on admitted states and an admitted variation.""",
r"""\begin{gathered}
R(\Sigma)=K\text{ locally}\Rightarrow DR(\Sigma)=0,\\
H_n:=DJ_{\Sigma_n}(Dh_{\Sigma_n}M_nv,0),\qquad
P_n:=DJ_{\Sigma_n}(0,Dp_{\Sigma_n}M_nv),\\
\forall n\;(H_n+P_n=0),\qquad
\forall n\;(P_n\ne0\leftrightarrow H_n\ne0).
\end{gathered}""",
r"""Differentiate the composition. The derivative of a constant is zero; linearity separates the horizontal and phase terms. If either contribution is nonzero, its balancing partner is nonzero.""",
r"""This is stationarity of the returned kernel as the state varies, not stationarity of the whole state. It does not assert a zero spatial gradient of $K(z,w)$. No separate vanishing of an angular contribution is required.""",
r"""What verified joint formula identifies the two contributions for our intended realization?""")

card('Analytic evaluation and presentation independence',
[('Analytic', 'StableAt'), ('Analytic', 'stable_unique'), ('Analytic', 'Realizes')],
r"""An analytic presentation is a family of approximations to an output. Stability means that every allowed presentation converges to the same output. The realization bridge identifies these stable outputs with the actual action.""",
r"""Nonempty presentation types and a filter. Uniqueness needs a Hausdorff output space and a nontrivial filter. The correspondence \texttt{Realizes} is an explicit bridge supplied to downstream theorems.""",
r"""\begin{gathered}
\operatorname{Stable}(\Sigma,y)\leftrightarrow
\forall p\;[\operatorname{Pres}(\Sigma,p)\Rightarrow\operatorname{Lim}(p,y)],\\
\forall \Sigma,x,y\;[\operatorname{Stable}(\Sigma,x)\land\operatorname{Stable}(\Sigma,y)\Rightarrow x=y],\\
\operatorname{Realizes}\leftrightarrow
\forall \Sigma,K',\Sigma'\;[O(\Sigma,K',\Sigma')\leftrightarrow\operatorname{Stable}(\Sigma,(K',\Sigma'))].
\end{gathered}""",
r"""Choose a presentation of the same input and apply uniqueness of limits. Combining \texttt{Realizes} with a transition gives the stable pair $(K,\Sigma^{\prime})$. Different inputs may have different successor components.""",
r"""This formalizes the consistency test associated with analytic evaluation. It does not calculate an unknown limit or prove that a chosen presentation system realizes the action simply by naming it.""",
r"""Which concrete presentation and convergence proofs should supply this bridge?""")

card('A nonzero complex kernel supplies a real phase line',
[('PhaseResponse', 'phaseLine'), ('PhaseResponse', 'kernel_supplies_phase'), ('PhaseResponse', 'generated_kernel_supplies_phase')],
r"""In a complex RKHS, a nonzero kernel has a nonzero kernel section. Multiplying that section by a unit complex phase produces a nonzero real tangent and a one-dimensional real phase line.""",
r"""A complex RKHS $H$, or its construction from a positive kernel; $\exists z,w\;K(z,w)\ne0$. Write $K(\cdot,w)$ for a section.""",
r"""\begin{gathered}
(\exists z,w\;K(z,w)\ne0)\Rightarrow\exists w\;[K(\cdot,w)\ne0\\
\land\operatorname{Deriv}(t\mapsto e^{it}K(\cdot,w),0,iK(\cdot,w))
\land iK(\cdot,w)\ne0\\
\land\dim_{\mathbb R}\operatorname{span}_{\mathbb R}\{iK(\cdot,w)\}=1].
\end{gathered}""",
r"""A nonzero pairing requires a nonzero section. Multiplication by $i$ is injective, the phase curve has derivative $iK(\cdot,w)$, and a nonzero real singleton spans a real line.""",
r"""This supplies a phase tangent in the complex realization. Step 07 needs a nonzero contribution after applying the joint derivative. Identifying that contribution with this tangent is a separate use of the realization, not an automatic property of a nonzero vector.""",
r"""Does our joint evaluation transmit this phase tangent nontrivially?""")

card('Kernel-generated representation and its measure',
[('KernelRealization', 'ofKernel'), ('KernelRealization', 'section_apply'), ('KernelRealization', 'section_inner'), ('KernelRepresentation', 'generated_counting_representation'), ('PointMeasureObstruction', 'no_diagonal_reproduction')],
r"""A positive $K$ constructs its RKHS $H_K$. Values and sections belong to that one construction. A basis gives exact counting-measure reproduction; a finite example tests weights on the original points.""",
r"""Positive $K$ and the RKHS construction. The shared \texttt{KernelRealization} binds the evaluator to the datum; \texttt{ofKernel} proves the connection. The counting index $i$ labels basis vectors, not necessarily points of $X$.""",
r"""\begin{gathered}
H_K:=\operatorname{RKHS}(K),\qquad\forall z,w\;K(\cdot,z)(w)=K(w,z),\\
\forall z,w\;\langle K(\cdot,z),K(\cdot,w)\rangle=K(z,w),\\
\exists b\;\forall z,w\;K(z,w)=\int\!\langle K(\cdot,z),b_i\rangle\langle b_i,K(\cdot,w)\rangle\,d\#(i),\\
G=\begin{pmatrix}2&1\\1&2\end{pmatrix}\quad\Rightarrow\quad
\forall d_1,d_2\in\mathbb R\;G\operatorname{diag}(d_1,d_2)G\ne G.
\end{gathered}""",
r"""The generated RKHS has kernel $K$ by construction. Its section identities and Hilbert-basis expansion give the integral. Comparing matrix entries proves the finite obstruction.""",
r"""The finite obstruction tests only diagonal weights on the original points. It is not a counterexample to the full datum. Step 37 proves preservation of a fixed kernel-weighted metric measure through the actual return. Its identification with the intended spatial measure still needs to be established.""",
r"""Which measure in the intended model is the one retained through reproduction?""")

card('Fixed measure forbids scalar repair',
[('FixedMeasure', 'ReproducesWith'), ('FixedMeasure', 'convolution_scale'), ('FixedMeasure', 'scale_eq_one_of_same_measure')],
r"""Once kernel reproduction is expressed using a fixed measure, rescaling a nonzero kernel cannot preserve the same reproducing equation unless the scalar is one.""",
r"""Integrability and reproduction for $K$ and $cK$ with the same $\mu$; $c\ne0$; a nonzero value of $K$.""",
r"""\begin{gathered}
(K*_{\mu}K)(z,w):=\int K(z,x)K(x,w)\,d\mu(x),\\
(cK)*_{\mu}(cK)=c^2(K*_{\mu}K),\\
\forall c\;[(K*_{\mu}K=K)\land((cK)*_{\mu}(cK)=cK)\\
\land c\ne0\land(\exists z,w\;K(z,w)\ne0)\Rightarrow c=1].
\end{gathered}""",
r"""Substitute the two reproduction equations into the scaling identity. At a nonzero kernel value, cancellation gives $c^2=c$ and then $c=1$.""",
r"""This theorem compares kernels under one fixed measure. It does not authorize replacing the measure after an unsuccessful return. Connecting the measure to the same metric and action remains a realization task.""",
r"""Are all later proposed returns tested against this same fixed measure and representative?""")

card('Kernel preservation determines the Gram operator',
[('KernelTransport', 'ReturnsKernel'), ('KernelTransport', 'adjoint_comp_eq_id'), ('ReturnInvariant', 'returns_iff_gram')],
r"""Testing a bounded complex-linear map on every pair of kernel sections determines its Gram operator on the entire RKHS. Exact kernel return is equivalent to $T^*T=I$.""",
r"""A complex Hilbert RKHS and a bounded complex-linear map $T$. Completeness and the reproducing-kernel density facts are part of this analytic setting.""",
r"""\begin{gathered}
\operatorname{Ret}(T)\leftrightarrow\forall z,w\;
\langle T[K(\cdot,z)],T[K(\cdot,w)]\rangle=K(z,w),\\
\forall T\;[\operatorname{Ret}(T)\leftrightarrow T^*T=I],\\
\forall T\;[\operatorname{Ret}(T)\Rightarrow\forall v,w\;
\langle Tv,Tw\rangle=\langle v,w\rangle].
\end{gathered}""",
r"""The section pairings force $T^*T-I$ to vanish on a dense generating family. Continuity extends the identity to $H$; the converse follows by substitution.""",
r"""The action must be connected to these evaluated pairings. \texttt{gram_return_of_transition} supplies that connection when the actual output has the verified Gram formula. The theorem alone does not declare an arbitrary $T$ to be the DRK action.""",
r"""Where is the actual returned first component proved equal to this Gram evaluation?""")

card('A preserving flow gives a skew generator',
[('ReturnInvariant', 'skew_of_kernel_flow')],
r"""The infinitesimal generator of a differentiable kernel-preserving flow is skew-adjoint. This provides the sign structure used in the return invariant.""",
r"""A family $U(t)$ with $U(0)=I$, derivative $Qv$ at zero for each $v$, and exact kernel return for $U(t)$ near zero.""",
r"""\begin{gathered}
U(0)=I\land\forall v\;\operatorname{Deriv}(t\mapsto U(t)v,0,Qv)\\
\land\operatorname{Near}_0(\operatorname{Ret}(U(t)))
\quad\Rightarrow\quad Q^*=-Q.
\end{gathered}""",
r"""Differentiate the preserved inner product $\langle U(t)v,U(t)w\rangle$. The derivative is $\langle Qv,w\rangle+\langle v,Qw\rangle=0$ for every pair, which is the skew-adjoint identity.""",
r"""The flow and its relation to the actual return must be exhibited. No eigenbasis or finite-dimensional channel hypothesis is used in this argument.""",
r"""What construction supplies this flow from the same operator and kernel used in the datum?""")

card('The two-term return and its invariant',
[('ReturnInvariant', 'twoTerm'), ('ReturnInvariant', 'gram_identity'), ('ReturnInvariant', 'negative_quadratic_of_return')],
r"""For the two-term return $T=aI+bQ$, exact reproduction constrains the square of the generator. A nonzero response forces a negative quadratic relation and an ellipse for the return coefficients.""",
r"""$a,b\in\mathbb R$, $Q^*=-Q$, $b\ne0$, $\operatorname{Ret}(T)$, and $\exists v\;Qv\ne0$. The two-term form is an explicit operator formula in this theorem.""",
r"""\begin{gathered}
T=aI+bQ\quad\Rightarrow\quad T^*T=a^2I-b^2Q^2,\\
\operatorname{Ret}(T)\land b\ne0\Rightarrow
Q^2=\frac{a^2-1}{b^2}I,\\
\operatorname{Ret}(T)\land b\ne0\land(\exists v\;Qv\ne0)\\
\Rightarrow\exists\omega>0\;[Q^2=-\omega^2I\land a^2+\omega^2b^2=1].
\end{gathered}""",
r"""Multiply $aI-bQ$ by $aI+bQ$. Exact return sets the result equal to $I$. Pairing $Q^2$ with a vector having nonzero $Qv$ forces its scalar coefficient to be negative.""",
r"""This derives the quadratic relation and its sign. It does not yet restrict how many independent response vectors carry the same generated algebra.""",
r"""Have we proved the two-term formula for the same operator used in this dimension argument?""")

card('Complexity and Euler return from the quadratic',
[('ConjunctiveReturn', 'scalarMap'), ('ConjunctiveReturn', 'generated_algebra_dimension'), ('ConjunctiveReturn', 'exponential_formula'), ('ConjunctiveReturn', 'ScalarConclusions')],
r"""Normalize $Q$ to an operator $J$ with $J^2=-I$. The real algebra generated by this operator is isomorphic to the complex numbers, and its exponential gives the Euler return.""",
r"""A nontrivial real normed algebra; $\omega>0$ and $Q^2=-\omega^2I$. Completeness is used for the exponential results. In the main route these facts come from Step 14.""",
r"""\begin{gathered}
J=\omega^{-1}Q,\qquad J^2=-I,\qquad
\mathbb R[Q]\simeq_{\mathbb R\text{-alg}}\mathbb C,\\
\dim_{\mathbb R}\mathbb R[Q]=2,\\
\forall t\in\mathbb R\;\exp(tQ)=\cos(t\omega)I+\sin(t\omega)J,\\
\exp(\pi Q/\omega)+I=0,\qquad \exp(2\pi Q/\omega)=I.
\end{gathered}""",
r"""Send $i$ to $J$ and identify the range with the generated algebra. The quadratic relation reduces the exponential series to its even and odd parts.""",
r"""\texttt{ScalarConclusions} packages skewness, $Qu\ne0$, the negative quadratic, ellipse, two-dimensional generated algebra, and Euler returns. Its algebra dimension counts independent operators $I,Q$; a boundary dimension count needs an action on the specified response, treated in Step 23.""",
r"""Is the generated complex action the same complex structure used in the geometric dimension formula?""")

card('The full conjunction on the actual orbit',
[('ConjunctiveReturn', 'joint_recursive_consequences')],
r"""This theorem packages actual state history, analytic evaluation, retained produced response, balance and scalar Euler conclusions. This recursive assembly is useful for that route; the standalone scalar theorem and direct matrix dimension theorem do not require it.""",
r"""Branch; analytic realization; one shared kernel realization; differentiability and local metric preservation of $\operatorname{next}$ (supplied by the formula bridges when applicable); a differentiable joint formula; preserving flows $U_\Sigma$; nonzero $b_\Sigma$; an actual Gram formula; an admitted variation; and the two orbitwise identifications listed below.""",
r"""\begin{gathered}
w_n=M_n(\Sigma)v,\quad Dh_{\Sigma_n}w_n=Q_{\Sigma_n}u_{\Sigma_n},\quad P_n\ne0,\\
\text{these inputs}\Rightarrow\forall n\;\bigl[
O(\Sigma_n,K,\Sigma_{n+1})\land\operatorname{Stable}(\Sigma_n,(K,\Sigma_{n+1}))\\
\land(0,w_{n+1})\in\operatorname{Resp}_{\mathrm{pair}}(\Sigma_n)
\land\operatorname{AV}(\Sigma_{n+1},w_{n+1})\\
\land\|w_n\|=\|v\|\land H_n+P_n=0
\land\operatorname{SC}(Q_{\Sigma_n},u_{\Sigma_n},a_{\Sigma_n},b_{\Sigma_n})\bigr].
\end{gathered}""",
r"""At each updated state, exact output plus the Gram identification supplies kernel return. Differentiated balance and the nonzero phase contribution supply $Qu\ne0$. The flow supplies skewness. Steps 14--15 then supply the scalar conclusions.""",
r"""The conjunction uses every listed family of inputs, but not every conclusion depends on every input. The next page records those uses. This theorem does not include a boundary-absorber equality in its conclusion. The realization records the existing maintained-kernel equality once; the action-to-Gram formula remains explicit.""",
r"""Which realization formulas in this signature have already been proved for our chosen construction?""")

card('Which conjunction inputs are actually used?',
[('ConjunctiveReturn', 'joint_recursive_consequences'), ('WholeStateResponse', 'response_metric_of_gram_action'), ('KernelGeometryBridge', 'actual_local_geometry_of_scalar_action')],
r"""This dependency review separates independent outputs of Step 16. It also records existing bridges that can supply analytic inputs when their verified action formula applies.""",
r"""Use $B$ for branch data, $D$ for differentiability, $M$ for local metric preservation, $G$ for the actual Gram formula and maintained-kernel identification, $J$ for the differentiated joint formula, $U$ for the preserving flow, and $N$ for response identification and nonzero phase contribution.""",
r"""\begin{aligned}
B&\Rightarrow\text{exact output at each }\Sigma_n,\\
B+\operatorname{Realizes}&\Rightarrow\text{stable output},\\
B+D+\operatorname{AV}&\Rightarrow\text{retained recursive response},\\
B+D+M&\Rightarrow\|M_nv\|=\|v\|,\\
B+D+J+\operatorname{AV}&\Rightarrow H_n+P_n=0,\\
B+G+J+D+U+N+\operatorname{AV}+(b\ne0)&\Rightarrow\operatorname{SC}\text{ along the orbit}.
\end{aligned}""",
r"""These summarize dependencies, with $+$ meaning conjunction. Step 05 derives $D$ directly from the local two-term action formula, without scalar conclusions or metric preservation. A verified local Gram action also supplies derivative and metric preservation; Step 27 gives the latter from independently established scalar conclusions.""",
r"""Do not use a scalar conclusion to justify a premise of its own derivation without an independent route. The proof currently obtains scalar conclusions without using the metric-preservation output. Neither metric preservation nor analytic stability alone supplies primitive-line containment.""",
r"""Can we replace a supplied input here with an existing formula theorem without creating a dependency cycle?""")

card('C7: what equality is being proved?',
[('Exhaustion', 'ResponseData'), ('Exhaustion', 'C7'), ('Exhaustion', 'c7_of_return_identity')],
r"""This C7 route specifies a boundary response subspace $V$ and an absorber $L\subseteq V$. C7 is their equality. The theorem derives it from a return identity and $T(V)\subseteq L$. Here $V$ does not denote all produced content or every variation retained in $\Sigma'$.""",
r"""Subspaces $L\subseteq V$; a map $T$ and scalar $c$; $cTv-T(Tv)=v$ for all $v$; and $T(V)\subseteq L$.""",
r"""\begin{gathered}
\operatorname{C7}(V,L)\leftrightarrow V=L,\\
L\subseteq V\land\forall v\;(cTv-T(Tv)=v)\\
\land\forall v\;(v\in V\Rightarrow Tv\in L)
\quad\Rightarrow\quad V=L.
\end{gathered}""",
r"""For $v\in V$, the image $Tv$ belongs to $L\subseteq V$, so $T(Tv)$ also belongs to $L$. The return identity writes $v$ as a linear combination of two members of $L$. Thus $V\subseteq L$, giving equality.""",
r"""No inherited finite-channel or finite-dimensional absorber premise occurs in this route. The meaning of C7 depends on which $V$ and $L$ are supplied; it is not a predicate with one hidden universal absorber.""",
r"""Which concrete response and absorber should instantiate this equality in the selection argument?""")

card('The established C7 contradiction and kernel defect',
[('JointResponse', 'twoTerm_return_identity'), ('JointResponse', 'kernel_defect_of_not_c7_twoTerm'), ('ReturnInvariant', 'nonzero_gram_has_defect')],
r"""This is the proved contradiction argument for the specified boundary subspace $V$: under $T(V)\subseteq L$, failure of C7 forces a nonzero kernel defect. Exact reproduction rules out that defect and therefore forces C7.""",
r"""$T=aI+bQ$, $Q^*=-Q$, $L\subseteq V$, and $T(V)\subseteq L$. These same response objects occur throughout the argument. No finite-dimensional absorber is assumed.""",
r"""\begin{gathered}
\Delta_T(z,w):=\langle T[K(\cdot,z)],T[K(\cdot,w)]\rangle-K(z,w),\\
\operatorname{Ret}(T)\Rightarrow\forall v\;(2aTv-T^2v=v),\\
V\ne L\Rightarrow\exists z,w\;\Delta_T(z,w)\ne0,\\
(\forall z,w\;\Delta_T(z,w)=0)\Rightarrow V=L.
\end{gathered}""",
r"""Assume all defects vanish. The Gram theorem gives $T^*T=I$; skewness gives $T^*=2aI-T$. Step 18 yields $V=L$, contradicting the assumed inequality. Equivalently, a nonidentity Gram operator has a detectable section pairing.""",
r"""The defect is existential: some pair of evaluations fails. It need not be a uniform factor $c\ne1$ multiplying every kernel value. Containment is a premise of this proved implication; C7 itself is not.""",
r"""For this C7 route, which evaluation formula supplies $T(V)\subseteq L$ on the specified boundary subspace?""")

card('C7 is connected to the actual recursive return',
[('ConjunctiveReturn', 'kernel_defect_zero_at_recursive_return'), ('ConjunctiveReturn', 'recursive_scalar_conclusions_with_c7'), ('ConjunctiveReturn', 'recursive_evaluated_c7_and_renewed_response')],
r"""The contradiction is applied at the actual updated states, not to an unrelated sequence of operators. The actual first component supplies zero defect at each return, while the whole produced variation continues to the next state.""",
r"""A branch and the shared kernel realization and actual Gram formula; scalar conclusions and the corresponding containment at each $\Sigma_n$. The retained-response theorem also uses the differentiability and admitted-variation data.""",
r"""\begin{gathered}
\forall n,z,w\;\Delta_{T_{\Sigma_n}}(z,w)=0,\\
\forall n\;[\operatorname{SC}_{\Sigma_n}\land T_{\Sigma_n}(V_n)\subseteq L_n]
\Rightarrow\forall n\;V_n=L_n,\\
\forall n\;\operatorname{AV}(\Sigma_{n+1},M_{n+1}v)
\quad\text{with the same actual orbit }\Sigma_{n+1}=\operatorname{next}(\Sigma_n).
\end{gathered}""",
r"""At each admitted state, substitute the actual exact output into the Gram formula. Apply the C7 contradiction from Step 19. The separate produced-response theorem supplies renewed admissibility of the transported whole-state response.""",
r"""The recursive theorem quantifies over all stages and connects their states and derivatives. Orbitwise scalar and containment formulas still have to be available at each stage; the theorem does not derive every next-stage formula from C7 alone.""",
r"""Can the needed formulas be stated once on all admitted states, so that admission automatically renews them?""")

card('The evaluated-image absorber closes without a size bound',
[('Exhaustion', 'evaluated'), ('JointResponse', 'evaluated_response_c7'), ('ConjunctiveReturn', 'recursive_evaluated_response_with_c7')],
r"""Choose the absorber to be the entire evaluated image $L=T(V)$. If $V$ is stable under $Q$, the return maps it into itself. The C7 identity then shows that the image is all of $V$.""",
r"""$Q(V)\subseteq V$, $T=aI+bQ$, skewness and exact return. In the recursive version these statements are supplied along the actual orbit.""",
r"""\begin{gathered}
Q(V)\subseteq V\Rightarrow T(V)\subseteq V,\\
L:=T(V),\\
Q^*=-Q\land\operatorname{Ret}(T)\land Q(V)\subseteq V
\Rightarrow V=T(V)=L.
\end{gathered}""",
r"""Containment into $L$ is true by construction. The inverse-polynomial identity proves $V\subseteq T(V)$, and stability gives the reverse inclusion.""",
r"""This establishes C7 for the evaluated-image response with no independent line-containment assumption. It asserts surjectivity on $V$, without identifying it with one generated line. Such a line identification belongs to the subsequent C7-based dimension route; it is not required by the direct matrix route.""",
r"""If using the C7-based dimension route, which result identifies this image with its generated absorber?""")

card('Auditing a proposed single-channel bridge',
[('Exhaustion', 'SingleChannel'), ('JointResponse', 'single_channel_evaluation_iff_c7'), ('JointResponse', 'identify_evaluated_absorber')],
r"""The code tests the strength of assuming that the full evaluated image is a single channel. For a nonzero primitive line, this assumption is equivalent to the required exhaustion under the stated return and stability conditions.""",
r"""A nonzero single-channel subspace $L\subseteq V$; $Q(V)\subseteq V$; skew two-term exact return. Here linear independence is over the relevant complex scalar field.""",
r"""\begin{gathered}
\operatorname{Single}(W)\leftrightarrow
\forall u,v\;[(u\in W\land v\in W)\Rightarrow\neg\operatorname{LI}(u,v)],\\
\operatorname{Single}(T(V))\leftrightarrow V=L.
\end{gathered}""",
r"""Step 21 gives $T(V)=V$. A nonzero line inside a space with no independent pair must equal that space. Conversely, if $V=L$, its returned image is single-channel.""",
r"""This is a useful proved equivalence, not a derivation of single-channel behavior from the abstract datum. An independent factorization calculation can establish the left side; merely supplying it as a field does not close the identification.""",
r"""Which existing calculation proves the complete-image factorization without assuming its conclusion?""")

card('From C7 and Euler action to complex dimension two',
[('C7Euler', 'c7_iff_generated_exhaustion'), ('C7Euler', 'complex_dimension_of_c7'), ('C7Euler', 'boundary_dimension_two_of_return_containment')],
r"""On this C7-based route, the Euler algebra acts on a specified boundary subspace $V$. If the generated orbit of one nonzero vector equals $V$, then $V$ has complex dimension one, and the geometric count gives $n=2$. This is not a restriction on the response retained in $\Sigma'$, or an input to the direct matrix route.""",
r"""Scalar conclusions; a $Q$-stable boundary subspace $V$ containing $u\ne0$; containment into $L=\operatorname{span}_{\mathbb C_Q}\{u\}$, or C7 for this same absorber; and $\dim_{\mathbb C_Q}V=n-1$.""",
r"""\begin{gathered}
\operatorname{C7}(V,L)\leftrightarrow
\forall v\in V\;\exists q\in\mathbb R[Q]\;(qu=v),\\
\operatorname{C7}(V,L)\land u\ne0\Rightarrow\dim_{\mathbb C_Q}V=1,\\
\dim_{\mathbb C_Q}V=1\land\dim_{\mathbb C_Q}V=n-1\Rightarrow n=2.
\end{gathered}""",
r"""The complex scalar action is induced by the generated algebra. Exhaustion makes $c\mapsto cu$ surjective; nonzero $u$ makes it injective. Thus the response is one complex line. The last step is arithmetic.""",
r"""$\mathbb C_Q$ names the induced scalar structure. The geometric boundary count must concern that same structure. C7 for $L=T(V)$ alone does not substitute for C7 with $L=\mathbb C_Q u$ until those absorbers are identified.""",
r"""Is the induced complex line already identified with the entire geometric horizontal boundary?""")

card('Concrete factorization in two complex dimensions',
[('KernelBoundaryResponse', 'kernel'), ('KernelBoundaryResponse', 'centered_two_return_real_factorization'), ('KernelBoundaryResponse', 'third_remainder_survives')],
r"""The canonical ball formula supplies explicit kernel symmetries and horizontal response tests. At a nonzero centered point in $\mathbb C^2$, the horizontal space is precisely one complex line. In $\mathbb C^3$, a second horizontal coordinate gives a nonzero remainder.""",
r"""$K_m(z,w)=(1-\langle w,z\rangle)^{-m-1}$; centered point $z=(\rho,0,\ldots)$ with $\rho\ne0$; horizontal vectors satisfy $\langle z,v\rangle=0$. For the real return basis, $Q=i\kappa I$ with $\kappa\ne0$.""",
r"""\begin{gathered}
v\in z^\perp\subset\mathbb C^2\Rightarrow\exists\alpha,\beta\in\mathbb R\;
cv=\alpha u+\beta Qu,\quad u=e_1,\\
e_2\in(\tfrac12e_0)^\perp\subset\mathbb C^3,\qquad
\operatorname{rem}_{e_1}(e_2)=e_2,\\
\forall c\ne0\;\operatorname{rem}_{e_1}(ce_2)=ce_2\ne0.
\end{gathered}""",
r"""The horizontal equation removes coordinate zero. In two dimensions only coordinate one remains, and its complex coefficient expands in the real basis $u,Qu$. In three dimensions coordinate two survives that decomposition.""",
r"""This proves the factorization for the chosen two-dimensional model and failure of that particular line factorization in the three-dimensional model. A returned remainder becomes a kernel defect only through a verified evaluation law such as the containment/defect bridge in Step 19.""",
r"""Which evaluation law turns the surviving remainder into failure of the required full reproduction?""")

card('The reverse return and geometric completeness',
[('GeometricReturn', 'two_sided_inverse_of_return'), ('GeometricReturn', 'endpoint_of_scalar_conclusions'), ('GeometricReturn', 'signed_rates_of_scalar_conclusions')],
r"""A skew two-term exact return has the explicit inverse $aI-bQ$. It is a surjective isometry, so it preserves Cauchy limits. The quadratic also restricts nonzero eigenvectors to two signed frequencies.""",
r"""A complete complex Hilbert space, skew $Q$, and exact return of $T=aI+bQ$; scalar conclusions for the frequency statements.""",
r"""\begin{gathered}
S=aI-bQ,\qquad ST=TS=I,\\
\operatorname{Ret}(T)\land Q^*=-Q\Rightarrow
\operatorname{Surj}(T)\land\operatorname{Isom}(T),\\
\operatorname{Cauchy}(x_j)\Rightarrow\exists x\;
[x_j\to x\land Tx_j\to Tx],\\
Qv=irv\land v\ne0\Rightarrow r=\omega\lor r=-\omega.
\end{gathered}""",
r"""The two polynomials in $Q$ commute, so the one-sided Gram identity gives both inverse products. Completeness supplies the limit; isometry supplies continuity. Applying $Q^2=-\omega^2I$ to an eigenvector gives $r^2=\omega^2$.""",
r"""Frequency restriction does not count eigenvector multiplicities. These are results on the specified Hilbert space; an intrinsic spatial covering needs a point map, addressed next.""",
r"""Which geometric space is the domain of the return map when we invoke completeness?""")

card('Exact point kernels, metrics, and a covering',
[('KernelGeometryCover', 'MetricFromKernel'), ('KernelGeometryCover', 'surjective_covering_of_exact_kernel'), ('KernelGeometryCover', 'CH2_surjective_covering')],
r"""This is the metric part of the symmetry connection anticipated in Step 01. Exact preservation of the carried kernel preserves the metric derived from it. A complete isometric copy with local charts has closed and open image; connectedness then gives a surjective covering.""",
r"""Metric spaces $M,N$ with $M$ complete and nonempty, $N$ connected; a map $f$; the same distance readout $r$ for both kernels; exact kernel preservation; and $f$ a local homeomorphism.""",
r"""\begin{gathered}
\forall x,y\;d_M(x,y)=r(K_M(x,x),K_M(x,y),K_M(y,x),K_M(y,y)),\\
\text{the same relation on }N,\qquad
\forall x,y\;K_N(fx,fy)=K_M(x,y),\\
\Longrightarrow\operatorname{Isom}(f),\\
\operatorname{Complete}(M)\land\operatorname{Connected}(N)
\land\operatorname{LocalHomeo}(f)\\
\Longrightarrow\operatorname{Surj}(f)\land\operatorname{Cover}(f).
\end{gathered}""",
r"""Isometry gives closed image from completeness; local homeomorphism gives open image. A nonempty clopen subset of a connected target is the whole target. Because this map is globally isometric, the resulting cover is one-sheeted.""",
r"""The specialized CH$^2$ theorem transports this result through a supplied global chart $M\simeq\mathrm{CH2Ball}$. It does not construct an arbitrary state's intrinsic CH$^2$ geometry from one local patch. Step 28 supplies the charts for the explicit canonical return.""",
r"""Which of these geometric inputs belong to the explicit canonical construction, and which still need identification for an arbitrary admitted state?""")

card('Bridges from a verified actual-action formula',
[('KernelGeometryBridge', 'actual_local_geometry_of_scalar_action'), ('KernelGeometryBridge', 'admitted_covering_of_scalar_action'), ('KernelGeometryBridge', 'admitted_covering_of_stable_presentations')],
r"""For a verified scalar action on the same state Hilbert space, the code derives differentiability, local metric preservation, and an admitted covering. The predecessor clause supplies onto-ness. A stable analytic pair formula can supply the required action formula.""",
r"""Independently established scalar conclusions for $T$; an actual local formula $O(\widetilde\Sigma,K,T\widetilde\Sigma)$ for the differential result; that formula on all admitted states plus a branch for the covering result. The analytic variant adds \texttt{Realizes} and the stable pair formula.""",
r"""\begin{gathered}
\operatorname{SC}\land\operatorname{Near}_\Sigma(O(\widetilde\Sigma,K,T\widetilde\Sigma))
\Rightarrow D\operatorname{next}(\Sigma)=T\land\operatorname{LocalMetric}(\operatorname{next},\Sigma),\\
\operatorname{SC}\land\operatorname{Branch}\land
\forall \Sigma\,[A(\Sigma)\Rightarrow O(\Sigma,K,T\Sigma)]\\
\Rightarrow\operatorname{Surj}(\operatorname{next}|_{\{\Sigma\mid A(\Sigma)\}})
\land\operatorname{Cover}(\operatorname{next}|_{\{\Sigma\mid A(\Sigma)\}}),\\
\operatorname{Realizes}\land\operatorname{Stable}(\Sigma,(K,T\Sigma))
\Rightarrow O(\Sigma,K,T\Sigma).
\end{gathered}""",
r"""Step 05 already obtains the derivative from the local formula alone. Scalar conclusions additionally make the return a linear isometry with explicit inverse. The restriction uses the existing predicate $A(\Sigma)$. Prior production gives surjectivity, and a surjective isometry is a covering.""",
r"""No extra completeness or openness assumption on the admitted subset is required for this covering route. The formula linking the operator to the actual action remains essential. Step 36 additionally reads the internal kernel from these states and connects its symmetries to the existing geometric results.""",
r"""Can this verified action bridge replace the supplied metric and covering inputs in the chosen realization?""")

card('The canonical ball return has its own charts and cover',
[('KernelGeometryBridge', 'ballReturn'), ('KernelGeometryBridge', 'ballReturn_kernelSection'), ('KernelGeometryBridge', 'CH2Return_distance'), ('KernelGeometryBridge', 'CH2_recursive_covering')],
r"""This supplies the explicit symmetry action anticipated in Step 01. The same ball map preserves the carried kernel and its distance readout, transports kernel sections, and has an inverse giving local charts and a covering. The symmetry can move states and sections while retaining the kernel geometry through recursive compositions.""",
r"""A complex-linear isometry $U$ on the coordinate space. For \texttt{CH2Return}, scalar conclusions act specifically on \texttt{Chart 1}, which is $\mathbb C^2$.""",
r"""\begin{gathered}
U_B:B\simeq B,\qquad U_B(z)=Uz,\\
\forall z,w\;K_m(U_Bz,U_Bw)=K_m(z,w),\\
\forall z,w\;K_m(w,U_Bz)=K_m(U_B^{-1}w,z),\\
\operatorname{Cover}(U_B),\qquad
d_{\mathrm{CH2}}(U_Bz,U_Bw)=d_{\mathrm{CH2}}(z,w),\\
\forall n\;\operatorname{Cover}((U_{n-1})_B\circ\cdots\circ (U_0)_B).
\end{gathered}""",
r"""Norm preservation establishes forward and inverse membership in the ball. Inner-product preservation gives kernel equality. Substitution transports the section and preserves every fixed readout of the four kernel values. A section can change under this symmetry; it need not be fixed individually.""",
r"""The CH$^2$ readout is a defined distance expression; this file does not construct its complete intrinsic metric-space instance. The generic ball construction works in other dimensions too. Its CH$^2$ specialization proves existence of that return, not uniqueness among all DRK realizations.""",
r"""What connects this coordinate-ball return to the intrinsic evaluation geometry carried by $\Sigma$?""")

card('The vertical center and horizontal dimension',
[('BoundaryTest', 'central_iff_horizontal_zero'), ('BoundaryTest', 'invariant_real_linear_readout_zero'), ('BoundaryTest', 'ch3_center_test')],
r"""The boundary test computes the center of the model $E\times\mathbb R$ with its Heisenberg bracket. Unitary rotations preserve the bracket and fix the real vertical axis. This checks the phase/horizontal distinction inside the complex model.""",
r"""A complex inner-product space $E$ and the chosen bracket $[(x,t),(y,s)]=(0,2\operatorname{Im}\langle x,y\rangle)$.""",
r"""\begin{gathered}
\forall x,t\;[\operatorname{Central}(x,t)\leftrightarrow x=0],\\
\forall U,a,b\;[\operatorname{Unitary}(U)\Rightarrow
[\operatorname{rot}_U a,\operatorname{rot}_U b]=\operatorname{rot}_U[a,b]],\\
\forall U,t\;[\operatorname{Unitary}(U)\Rightarrow\operatorname{rot}_U(0,t)=(0,t)],\\
E=\mathbb C^2\Rightarrow
\dim_{\mathbb C}E=2\land\operatorname{Center}(E\times\mathbb R)=\{0\}\times\mathbb R.
\end{gathered}""",
r"""Pair a proposed nonzero horizontal central vector with $ix$; the bracket gives $2\|x\|^2$, a contradiction. Unitary invariance follows from inner-product preservation.""",
r"""This model has a single real center in every horizontal complex dimension. Thus its center calculation does not by itself select $n=2$. The full rank-one real/complex/quaternionic/octonionic classification is not constructed in this active module.""",
r"""Where is the actual DRK boundary identified with this model before applying a family classification?""")

card('Radial normalization tests',
[('BallNormalization', 'normalized_radial_mass'), ('BallNormalization', 'raw_radial_cutoff'), ('BallNormalization', 'raw_radial_cutoff_tendsto_atTop')],
r"""These scalar integrals distinguish a normalized radial mass from a raw divergent cutoff. They are explicit tests relevant to proposed ball measures.""",
r"""A natural number $n$ and cutoff $0\le a<1$. Relating these one-variable integrals to an actual multivariable kernel measure requires the appropriate polar-coordinate calculation.""",
r"""\begin{gathered}
\forall n\in\mathbb N\;\int_0^1(n+1)t^n\,dt=1,\\
\forall n,a\;[0\le a<1\Rightarrow
\int_0^a\frac{t^n}{(1-t)^{n+2}}\,dt
=\frac{1}{n+1}\left(\frac{a}{1-a}\right)^{n+1}],\\
\forall n\;\lim_{R\to\infty}\frac{R^{n+1}}{n+1}=+\infty.
\end{gathered}""",
r"""Differentiate the displayed primitive and use the fundamental theorem of calculus. Substitute $a=R/(1+R)$ to prove divergence.""",
r"""The divergence occurs for every $n$ in this test. It is not a proof that only CH$^3$ fails, nor a complete multivariable Bergman reproduction calculation. The normalized integral is a mathematical identity, not permission for post-return normalization.""",
r"""Which integral in the actual action is represented by each radial test?""")

card('The scalar Riesz absorber is an optional route',
[('ScalarResponse', 'unique_correction'), ('ScalarResponse', 'remainder_in_kernel'), ('ScalarResponse', 'exhaustion_of_metric_preserving_correction')],
r"""A nonzero real linear readout has a unique correction on its Riesz normal line. This separates balancing one scalar from exhausting the entire response.""",
r"""A real Hilbert space and nonzero continuous linear readout $r$; $n$ is its Riesz vector, $L=\mathbb Rn$, and $C_r(a)=a n/\|n\|^2$. For exhaustion, $L\subseteq V$ and norm preservation of the entire correction on $V$ are supplied.""",
r"""\begin{gathered}
\forall a\;\exists!v\in L\;(r(v)=a),\\
\forall v\;r(v-C_r(r(v)))=0,\\
L\subseteq V\land\forall v\in V\;(\|C_r(r(v))\|=\|v\|)
\Rightarrow V=L.
\end{gathered}""",
r"""The Riesz formula evaluates the normal-line correction exactly. The remainder lies in the orthogonal kernel. Pythagoras shows that preserving the full norm forces this remainder to vanish.""",
r"""This route is proved but is not needed for the inverse-polynomial C7 argument. A scalar readout can miss a nonzero vector; exact scalar balance alone is not the norm-preserving correction hypothesis.""",
r"""Does this route describe the actual evaluator, or should it remain a diagnostic lemma?""")

card('Earlier quadratic and metric routes',
[('QuadraticReturn', 'complex_classification'), ('QuadraticEuler', 'dimension_two_of_cyclic_response'), ('MetricReturn', 'complex_classification_of_metric')],
r"""The earlier route starts from a two-dimensional real algebra generated by $Q$. A positive periodic return or suitable metric-preserving flow classifies it as complex. Cyclic action then gives a one-dimensional complex response.""",
r"""A nontrivial complete commutative real normed algebra $\mathcal A$ with $\dim_{\mathbb R}\mathcal A=2$ and $Q$ generating it; a positive period for the periodic route, or the stated nonzero metric-response data for the metric route; cyclicity for the response dimension.""",
r"""\begin{gathered}
\dim_{\mathbb R}\mathcal A=2\land\operatorname{Generates}(Q,\mathcal A)
\land\exists\tau>0\;e^{\tau Q}=I
\Rightarrow\mathcal A\simeq_{\mathbb R\text{-alg}}\mathbb C,\\
u\ne0\land\forall v\in V\;\exists q\in\mathcal A\;(qu=v)
\Rightarrow\dim_{\mathbb C}V=1.
\end{gathered}""",
r"""A generated two-dimensional algebra has a quadratic relation. Periodicity rules out the real-root alternatives; the metric route forces the negative relation using preserved norms. An algebra equivalence then supplies the complex action.""",
r"""The newer Gram route derives the two-dimensional generated algebra in Step 15. It therefore does not need to inherit the old algebra-dimension premise. The earlier route remains useful as an independent result, rather than an extra requirement on the new proof.""",
r"""Which earlier lemmas should remain on the main path, and which should be supporting alternatives?""")

card('Recursive detection and the idempotence diagnostic',
[('RecursiveResponse', 'future_failure_excludes_variation'), ('RecursiveJoint', 'recursive_detection_iff_cyclicity'), ('SectionRecursion', 'recursive_domain_iff_fixed'), ('ResponseGap', 'extra_balances_forever')],
r"""Recursive constraints reject a direction if some future evaluation detects it. The code also checks when this detection assumption is already equivalent to exhaustion, and when an idempotent update prevents state evolution on a predecessor-closed domain.""",
r"""For detection, constraints $g=c$ on admitted states with derivatives $C_x$, and differentiable actual transport. For the fixed-state diagnostic only, add $\operatorname{next}^2=\operatorname{next}$; this is not a datum requirement. The response-gap construction tests selected abstract interfaces only.""",
r"""\begin{gathered}
\operatorname{AV}(\Sigma,v)\Rightarrow\forall n\;C_{\Sigma_n}M_nv=0,\\
(\exists n\;C_{\Sigma_n}M_nv\ne0)\Rightarrow\neg\operatorname{AV}(\Sigma,v),\\
\operatorname{next}^2=\operatorname{next}\Rightarrow
\left[\begin{aligned}
&\bigl(\forall\Sigma'\,[A(\Sigma')\leftrightarrow
\exists\Sigma\,(A(\Sigma)\land\operatorname{next}(\Sigma)=\Sigma')]\bigr)\\
&\qquad\leftrightarrow\forall\Sigma\,[A(\Sigma)\Rightarrow\operatorname{next}(\Sigma)=\Sigma]
\end{aligned}\right].
\end{gathered}""",
r"""Differentiate an admitted constraint along the iterated curve. For idempotence, write an admitted state as a predecessor's output and apply $\operatorname{next}^2=\operatorname{next}$. The explicit half-turn example separately exhibits an extra direction that balances at every step in a weaker model.""",
r"""Without idempotence, the fixed-state conclusion does not follow. Neither mandatory state equality nor mandatory inequality is established for full DRK. Future detection needs proof from the evaluator. The half-turn is a weaker-interface diagnostic, not a full DRK realization.""",
r"""Does our selected action evolve content, and what concrete evaluation detects any forbidden extra boundary response?""")

card('Optional target interfaces and a direct route',
[('JointResponse', 'Requirements'), ('JointResponse', 'NecessityTarget'), ('ConjunctiveReturn', 'C7FromFullConjunction'), ('C7Euler', 'boundary_selection_of_return_c7')],
r"""These interfaces package one route through C1--C7 necessity, selection and existence. They are optional bookkeeping, not mandatory intermediate lemmas. A direct dimension proof can bypass this packaging and obtain horizontal factorization afterwards.""",
r"""For the displayed target statements: a realization sort $\mathcal R$, datum predicate $D$, and seven requirement predicates. These are parameters used to express goals, not additional datum hypotheses.""",
r"""\begin{gathered}
\operatorname{NecessityTarget}\leftrightarrow
\forall r\in\mathcal R\;[D(r)\Rightarrow\bigwedge_{j=1}^{7}C_j(r)],\\
\text{selection target: }\quad
\forall r\in\mathcal R\;[D(r)\Rightarrow\operatorname{GeomCH2}(r)],\\
\text{existence target: }\quad
\exists r\in\mathcal R\;[D(r)\land\operatorname{GeomCH2}(r)].
\end{gathered}""",
r"""The companion \texttt{IsotropicSelection.lean} already proves \nolinkurl{dimension_two_from_existing_euler}. For $d\ge2$, uniform horizontal covariance gives $Q=\operatorname{diag}(\alpha,\beta,\ldots,\beta)$. The existing nonzero Euler quadratic gives $\alpha^2=\beta^2=-\omega^2$. Determinant-one preservation throughout that same Euler flow gives $\alpha+(d-1)\beta=0$. Therefore $(d-1)^2=1$, so $d=2$. Its next theorem derives complete horizontal factorization.""",
r"""The direct matrix route has no separate full-geometric-response, exhaustion or C7 premise. Its remaining supplied conditions are horizontal covariance and determinant-one flow for the represented Euler generator. The companion is checked separately and is outside the active import closure. The formulas above still describe intended endpoints; their particular interface names do not have to occur in the proof.""",
r"""Which existing symmetry and determinant results supply the two conditions for this same Euler flow?""")

card('The CH2 tangent commutators and Euler action',
[('CH2LieCommutators', 'tangent_commutator'), ('CH2LieCommutators', 'stabilizer_tangent_commutator'), ('CH2LieCommutators', 'tangentLieSpan_eq_su21'), ('CH2LieCommutators', 'su21_real_dimension'), ('CH2LieCommutators', 'Z_tangent_action'), ('CH2LieCommutators', 'Q_flow_eq_geometricFlow')],
r"""Calculate the Lie brackets in the explicit CH$^2$ model. The tangent generators produce the full stabilizer and hence the whole eight-dimensional real Lie algebra. The central stabilizer action is the same phase generator and flow already used by the canonical kernel calculation.""",
r"""The signature matrix $\eta=\operatorname{diag}(1,1,-1)$; tangent vectors $u,v\in\mathbb C^2$; anti-Hermitian matrices $A,B\in\mathfrak u(2)$; and the bracket $[M,N]=MN-NM$. Here $\mathfrak{su}(2,1)$ is defined by $M^\dagger\eta+\eta M=0$ and $\operatorname{tr}M=0$. The symbols $X(u)$ and $H(A)$ on this page denote matrices, rather than the point space and Hilbert space used elsewhere.""",
r"""\begin{gathered}
X(u)=\begin{pmatrix}0&u\\u^\dagger&0\end{pmatrix},\qquad
H(A)=\begin{pmatrix}A&0\\0&-\operatorname{tr}A\end{pmatrix},\\
\forall u,v\;[X(u),X(v)]=H(uv^\dagger-vu^\dagger),\\
[H(A),X(u)]=X((A+\operatorname{tr}(A)I)u),\quad
[H(A),H(B)]=H([A,B]),\\
\operatorname{Lie}_{\mathbb R}\langle X_1,Y_1,X_2,Y_2\rangle=\mathfrak{su}(2,1),\quad
\dim_{\mathbb R}\mathfrak{su}(2,1)=8,\\
Z=-\tfrac16([X_1,Y_1]+[X_2,Y_2]),\qquad [Z,X(u)]=X(iu),\\
Q=\operatorname{ad}_Z|_{\mathfrak p}\Rightarrow
Q^2=-I\land\forall t\in\mathbb R\;e^{tQ}=\cos(t)I+\sin(t)Q.
\end{gathered}""",
r"""Multiply the block matrices. The four real tangent generators are $X_1=X(e_1)$, $Y_1=X(ie_1)$, $X_2=X(e_2)$ and $Y_2=X(ie_2)$, using one-based coordinates on this page. Their brackets generate four independent stabilizer matrices. A coordinate equivalence with $\mathbb R^8$ proves full generation and dimension. The action of $Z$ multiplies the tangent by $i$; the existing quadratic-return exponential theorem gives the Euler formula. The Lean bridges identify this action and its exponential with \texttt{geometricGenerator} and \texttt{geometricFlow}.""",
r"""This is a proved calculation for the CH$^2$ candidate, appended without renumbering the previous review steps. It connects its tangent, stabilizer and phase action. The analogous block identities exist in higher complex dimensions, so this calculation alone is not a uniqueness theorem for realizations of the datum.""",
r"""Which part of the datum or the existing return theorems forces the particular tangent and bracket structure calculated here?""")

card('The internal kernel inherits symmetry through reproduction',
[('KernelCarriage', 'KernelCarriage'), ('KernelCarriage', 'symmetry_iff'), ('KernelCarriage', 'iterate_symmetry'), ('KernelCarriage', 'carried_section_symmetry'), ('KernelGeometryBridge', 'carried_isometry_of_kernel_symmetry'), ('KernelGeometryBridge', 'carried_CH2_recursive_symmetry')],
r"""Read the kernel from the whole state and connect its symmetries to the existing metric and section proofs. The state projection $\pi_K$ returns the internal kernel; it is an operation on $\Sigma$, not another independent kernel. The actual successor can still change the rest of the state.""",
r"""A realized kernel projection $\pi_K$, with proof that proper carriage identifies $\pi_K(\Sigma)$ with $K$. Use the same evaluator as before. Write $\operatorname{Sym}(k,f)$ for $\forall z,w\;k(fz,fw)=k(z,w)$ after evaluation. Recursion uses a branch. Section transport uses a bijection $f$; the metric result uses a fixed kernel readout $r$ for the underlying metric.""",
r"""\begin{gathered}
\forall\Sigma\;[A(\Sigma)\Rightarrow\pi_K(\Sigma)=K],\\
\forall\Sigma,f\;[A(\Sigma)\Rightarrow
(\operatorname{Sym}(\pi_K(\Sigma),f)\leftrightarrow\operatorname{Sym}(K,f))],\\
A(\Sigma)\Rightarrow\forall n\;[\pi_K(\Sigma_n)=K\land
(\operatorname{Sym}(\pi_K(\Sigma_n),f)\leftrightarrow\operatorname{Sym}(K,f))],\\
A(\Sigma)\land\operatorname{Sym}(\pi_K(\Sigma),f)\Rightarrow
\forall z,w\;K(w,fz)=K(f^{-1}w,z),\\
A(\Sigma)\land\operatorname{Sym}(K,f)\land
\operatorname{MetricFromKernel}(\pi_K(\Sigma),r)\Rightarrow\operatorname{Isom}(f).
\end{gathered}""",
r"""Admission supplies proper carriage, which identifies the internal kernel. Substitution proves equality of the symmetry conditions. Induction along the same successor preserves admission and this equality. The section theorem uses the existing section evaluations; the metric theorem invokes Step 26. The canonical CH$^2$ symmetry from Step 28 supplies the symmetry proof at every actual iterate.""",
r"""The check constructs states $(K,(v,m))$ with $v\ne0$, rotates $v$ by $i$ and increments $m$. It proves predecessors, renewed admission, unchanged internal kernel, its recursive CH$^2$ symmetry, and that the whole state always changes. This is a concrete carriage/return test, not full intrinsic DRK selection. The structural projection agreement is explicit; no symmetry or state-fixedness field has been added to the datum. This step concerns the internal kernel geometry. Step 37 addresses comparisons on the whole admitted-state domain using its full metric readout.""",
r"""How does the intended whole-state construction implement this kernel projection from its proper substructure?""")


card('Exact return, whole-state metric, and measure',
[('KernelGeometryMeasure', 'maintained_kernel_return'), ('KernelGeometryMeasure', 'admitted_iterate_val'), ('KernelGeometryMeasure', 'state_eq_of_section_eq'), ('KernelGeometryMeasure', 'recursive_maintained_geometry'), ('KernelGeometryMeasure', 'scale_eq_one_after_measure_transport')],
r"""Connect internal carriage to exact comparisons on the whole admitted-state domain, then preserve its metric and a fixed measure through the actual recursive return. This uses the existing successor and maintained kernel. It does not introduce another state or require the successor to equal its input.""",
r"""The existing branch, internal-kernel projection, scalar conclusions and realization. On the admitted states, verify $K(\cdot,\operatorname{next}\Sigma)=T K(\cdot,\Sigma)$ for the same two-term return, and the full metric readout of Step 26. Use the metric's Borel structure, a fixed exponent $d$, and a measurable fixed weight $\rho(K(\Sigma,\Sigma))$. All state variables below are admitted; $n\in\mathbb N$. For 37.7, require a nonzero evaluated kernel and $c\ne0$; $\operatorname{Rep}$ includes integrability and exact integral reproduction.""",
r"""\begin{gathered}
\forall n,\Sigma,\Theta\quad K(\operatorname{next}^{n}\Sigma,\operatorname{next}^{n}\Theta)=K(\Sigma,\Theta),\\
\forall n\quad[\operatorname{Isom}(\operatorname{next}^{n})\land\operatorname{Onto}(\operatorname{next}^{n})],\\
\forall\Sigma,\Theta\quad[K(\cdot,\Sigma)=K(\cdot,\Theta)\Rightarrow\Sigma=\Theta],\\
\mu(B):=\int_B \rho(K(\Sigma,\Sigma))\,d\mathcal H^{d}(\Sigma),\\
\forall n,B\quad[\operatorname{Meas}(B)\Rightarrow\mu((\operatorname{next}^{n})^{-1}(B))=\mu(B)],\\
\forall n,\Sigma\quad[\pi_K(\Sigma_n)=K\land O(\Sigma_n,K,\Sigma_{n+1})],\\
\operatorname{Rep}(\mu,K)\land\operatorname{Rep}((\operatorname{next}^{n})_*\mu,cK)\Rightarrow c=1.
\end{gathered}""",
r"""The scalar-return theorem and section/action formula preserve the same kernel comparisons. Iteration preserves them at every actual state. The fixed readout gives an isometry; admitted predecessors give onto-ness. Onto isometries preserve Hausdorff measure, and exact diagonal return preserves the fixed weight. Identical sections give zero whole-state distance, hence equal states. The existing internal carriage and pair-output theorems follow the same orbit. Finally, the transported measure equals the original measure, so Step 11 excludes nontrivial scalar repair.""",
r"""No independent isometry or measure-preservation premise is added. The section/action formula and full whole-state metric readout remain explicit realization evidence; extracting a stored kernel alone does not prove them. The prescription $\mu$ is fixed, with no later normalization adjustment. Identifying it with the manuscript's measure and proving reproduction under it remain open. In particular, this does not identify Hausdorff measure with the thermodynamic density. The concrete reflection check changes the state and preserves a nonconstant kernel-derived weight. This is a preservation bridge, not a completed CH$^2$ selection theorem.""",
r"""Which existing formula identifies this preserved measure with the measure prescribed by the intended DRK realization?""")
