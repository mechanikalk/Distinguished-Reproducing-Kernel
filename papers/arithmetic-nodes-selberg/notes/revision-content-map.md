# Content map for a mathematically correct revised Arithmetic Nodes article

Date: 2026-09-17. Authoritative source: the supplied 29-page `primes_sriram.pdf`, represented by `sources/arithmetic-nodes-extracted.txt`. The neighboring `prime-equation/tex/main.tex` is a different, later revision titled *Gaussian-Rational Prime Nodes on the Compact Dual Object*. Its new “single object” language does not supply the operator constructions absent from the PDF. Preserve the original files; write the revised article separately.

## Recommended mathematical spine

Retain the paper as an arithmetic-node construction with genuine positive-kernel geometry, an exact Gaussian zeta, and explicitly proved operator identities. The main new content should be the full-kernel trace-class operator and its exact determinant, followed by the proved obstruction to identifying that determinant with the completed Gaussian zeta. State the remaining fixed-self-adjoint resolvent theorem as an open target. The abstract and conclusion must distinguish established identities from that unresolved target.

## Original content to retain, repair, and label precisely

| Original part | Retainable result | Necessary revision |
| --- | --- | --- |
| §§1–2: domain and nodes | Choose B² ∩ Q(i)², reduced presentations p/q with gcd(p₁,p₂,q)=1, positive integer gap Δ=N(q)−|p₁|²−|p₂|², and K(x,x)=c_K(N(q)/Δ)³. | Q(i) is an explicit arithmetic input, not a consequence of the scalar field C alone. Use the actual positive Bergman kernel c_K(1−⟨z,w⟩)⁻³. |
| §§2–3: node equivalence and projection | Quotient reduced triples by common Gaussian units; π([p:q;Δ])=[q] is well-defined and surjective onto nonzero Gaussian integers modulo units. | Add the proof that two reduced presentations of the same point differ by a common unit. This establishes uniqueness of its denominator class and justifies later fibers. |
| §§4–5: atoms | For q nonunit, τ_G([q])=2 iff q is Gaussian irreducible; primality is constant on denominator fibers. | Present this as the usual atom criterion applied to the constructed denominator monoid. It does not itself derive a new characterization unavailable in ordinary arithmetic. |
| §§6–8: zeta | For Re s>1, Σ_[q]N(q)⁻ˢ=ζ_Q(i)(s)=ζ(s)L(s,χ₋₄), with Gaussian Euler product and ramified/split/inert rational factors. | Prove absolute convergence before rearranging, using the two-dimensional lattice sum. Distinguish this scalar identity from a determinant of any proposed shift. |
| §9: zero projection | A critical-line theorem for ζ_Q(i) would imply RH for ζ and GRH for L(s,χ₋₄); conversely those two statements give the corresponding theorem for the product in the open strip. | Keep conditional throughout. There are no pole cancellations in 0<Re s<1. Calling ζ a “projection” is explanatory terminology; no Hilbert-space projection has yet been constructed. |
| §9.3: full off-diagonal kernel | For x=p/q and y=v/r, Δ(x,y)=q conjugate(r)−⟨p,v⟩ and K(x,y)=c_K[q conjugate(r)/Δ(x,y)]³. | Include conjugations consistently. The diagonal norm does not determine the off-diagonal phase or overlap. |
| §§10–11: finite packets and spectral target | Actual normalized Bergman Gram matrices are positive Hermitian. A locally uniform entire limit of zero-free-half-plane finite characteristic determinants has only real zeros by Hurwitz. | State the topology, the nonzero limit, and the nonvanishing normalizers. Positivity forces raw Gram characteristic zeros to be nonnegative, so raw Gram matrices in a linear parameter cannot recover an even function with paired positive and negative zero ordinates. Use a signed/centered operator if pursuing this route. |
| §13: coprimality graph | For n≥2, the graph on Z/n with adjacency Aₙ(a,b)=1 iff gcd(a−b,n)=1 has exactly two distinct eigenvalues iff n is prime. Its eigenvalues are Ramanujan sums. | Replace the original incorrect proof by the connected-regular-graph proof below. State this as an ordinary rational coprimality construction or explicitly a one-coordinate slice; it is not the entire Gaussian node fiber. |
| §13.5: polynomial identity | n prime iff fₙ(X)=Σ_{1≤k<n, gcd(k,n)=1}Xᵏ equals Σ_{k=1}^{n−1}Xᵏ in Z[X]/(Xⁿ−1), equivalently Aₙ=J−I. | A coefficientwise restatement of primality. It does not derive AKS or a small-degree witness theorem. |
| §14.2: Goldbach recast | For even n≥4, Goldbach for n is equivalent to existence of 2≤p≤n−2 such that A_p and A_{n−p} each have two distinct eigenvalues. | Keep, if desired, as a short conditional/existential reformulation. It proves no nonemptiness. Remove the subsequent purported proof. |
| §15 and Appendix A: dimension comparison | In Bᵈ, the Bergman exponent is d+1 and Δ=N(q)−Σ_{j=1}ᵈ|p_j|²; changing d changes the full kernel and fibers. | The denominator monoid and Gaussian zeta are the same for every d≥1, witnessed by (1/q,0,…,0). The projected arithmetic therefore does not select d=2. The arithmetic field is an input in each comparison. |
| Appendix B: motivation | The author's Fixed Point Law and distinguished-kernel program may motivate choosing CH². | Keep as motivation, not an unstated proof of a determinant identity or a self-adjoint correspondence. A dependency must be stated as a precise theorem with applicable hypotheses and proof, not “closure” terminology alone. |

## Short proofs worth adding to the revised article

### Uniqueness of reduced presentations

Suppose v=(p₁,p₂,q) and v′=(p′₁,p′₂,q′) are primitive Gaussian triples representing the same point, so v′=cv for c=q′/q in Q(i). Bezout gives Gaussian a_j with a₁p₁+a₂p₂+a₃q=1. Multiplying by c shows c in Z[i]. Applying the same argument to v′ gives c⁻¹ in Z[i]. Hence c is a Gaussian unit. Thus node classes identify Gaussian-rational points uniquely.

For each denominator class [q], fix one representative q and take

    X_[q] = {p/q : p∈Z[i]², |p₁|²+|p₂|²<N(q), gcd(p₁,p₂,q)=1}.

This is finite, independent of the representative as a point set, and nonempty: X_[1]={0}; for nonunit q it contains (1/q,0). Their union is dense in B² because Gaussian-rational points are dense and reduction preserves the point.

### Exact divisor count

If [q]=∏_π[π]^{e_π}, unique factorization gives

    τ_G([q])=∏_π(e_π+1).

Ordered factorizations are counted by independently choosing the exponent of each prime in the first factor. This equals 2 exactly when one exponent equals 1 and all others vanish. It is an ordinary arithmetic theorem, not a complexity result.

### Correct two-eigenvalue proof

For n≥2, Aₙ is a simple undirected graph adjacency matrix, regular of degree d=φ(n). It is connected because the difference 1 is allowed. Suppose it has just two eigenvalues d and r. Connectivity makes the d-eigenspace the constants, so

    Aₙ=rI+(d−r)J/n.

All off-diagonal entries are equal. Since the graph has an edge, all are 1. Thus it is complete, every 1≤k<n is coprime to n, and n is prime. Conversely a prime modulus gives Aₙ=J−I and spectrum {n−1,−1}. This includes n=2.

The proof needs connectedness, regularity, and the adjacency condition. The original claim that *every circulant* with two eigenvalues is constant off its diagonal is false.

### Where the cyclic graph comes from

For a rational one-coordinate slice p=(k,0), q=n with 0≤k<n, Gaussian coprimality of the triple is equivalent to ordinary gcd(k,n)=1. The forward implication follows from an ordinary common prime divisor; the reverse follows from the integer Bezout identity when gcd(k,n)=1. This makes the graph an understandable arithmetic construction from a slice of the node data.

It is nevertheless a graph on **all** residue vertices, with allowed **differences** the coprime residues. The set of reduced numerator residues is not preserved by translation: n−1 is coprime to n but (n−1)+1≡0 is not. The full Gaussian condition gcd(p₁,p₂,q)=1 is a condition on two coordinates jointly and is not identical to scalar gcd(k,n)=1. Remove the original claim that a translation action on the full reduced-node set directly supplies this graph.

## Claims that must be removed or explicitly replaced

1. **The forward-shift Euler determinant.** Every finite coordinate compression of the norm-increasing shift is nilpotent, hence its determinant is 1. Its natural infinite realization is noncompact. Replace this with the proved prime-diagonal determinant/Fock trace, explicitly naming the changed operator.
2. **Zeros of a reciprocal determinant.** If det(I−T)⁻¹=ζ, zeta zeros would correspond to determinant poles, not zeros. No normalization convention fixes this sign of the divisor.
3. **The claimed Gram residual N(π)^{1−2Re s}.** Actual diagonal normalization depends on numerator gaps and the full pair. A prime step needs a specified numerator lift. It is not derived by cancelling a universal norm factor.
4. **Self-adjointness from compactness alone.** A compact manifold does not make every matrix or operator self-adjoint. A Hermitian infinite matrix needs a domain, boundedness or a valid extension argument. A family self-adjoint at real parameters need not have determinant zeros confined to real parameters.
5. **The literal positive compact kernel.** (1+⟨z,w⟩)⁻³ is not a positive scalar reproducing kernel, already on the two points 0 and (t,0). Cartan duality does not provide an isospectral intertwiner between an arithmetic shift and a Gram operator.
6. **The CP² multiplicity.** With eigenvalues ℓ(ℓ+2), the scalar multiplicity is (ℓ+1)³, not (ℓ+1)². Correct it if retained; the old numerical spectral-zeta comparison must be recomputed or removed.
7. **The proof of RH/GRH in §12 and all dependent summary claims.** Replace with exact constructions and the conditional resolvent theorem. “Single object,” “no residual,” and “the duality is the identification” are not proofs of operator equality.
8. **Fermat/Miller–Rabin equivalence.** Prime implies the Fermat congruences, but the converse is false even for all coprime bases, as 561 shows. The original simplification cascade ceases to be an equivalence at that step. No derivation of Miller–Rabin or AKS has been supplied.
9. **Algorithmic and recursive overclaims.** Ordinary primality already has a nonrecursive definition. Do not claim evaluation of the divisor count is proved computationally equivalent to factorization. Building n coprimality entries takes n gcd calculations; bit complexity and exact spectral evaluation need separate treatment. No polynomial-in-log-n speedup follows.
10. **Goldbach nonemptiness by definition.** Existence of a node or an additive decomposition does not make both summands prime. No theorem identifies the two-level coprimality condition with the critical-line spectral parameter. Remove §14.3 and the claim that the circle-method error arises from a recursive definition of primality.

## Did the original include hypotheses that resolve the missing bridge?

No proved quantitative or operator hypothesis was found that does so. The authoritative PDF actually contains the right caution before its unsupported §12:

- Original §9.3 explicitly says the scalar identity ζ_Q(i)=ζL cannot supply the spectral theorem and that the full off-diagonal kernel or a theta/trace regularization is needed.
- Original §9.4 says the off-diagonal kernel and Euler phases are insufficient by themselves.
- Original Theorem Target 10.1 requests the exact finite determinant limit. Its following discussion correctly identifies this as the next theorem to prove. The claimed preservation of real zeros must be implemented with locally uniform convergence, as in Hurwitz's theorem.
- Original §11 explicitly says its target is not proved and lists four obligations: construct the kernel Hilbert space, construct a self-adjoint operator, establish the completed determinant identity, and establish the nonvanishing normalization.

These are genuine **open targets**, not extra hypotheses already verified elsewhere in the supplied argument. Section 12 asserts they disappear under compact duality, but its displayed determinant and normalization calculations fail the explicit checks above. The later `prime-equation/tex/main.tex` removes the open-target framing and asserts the two presentations belong to one object; it adds no compatible domain map, intertwiner, trace evaluation, or limit estimate.

Finite packet symmetry itself is available. The set of nodes with N(q)≤R is finite and conjugation-invariant. Common unit scaling is already quotiented out, so closure under that presentation action imposes no additional condition on nodes. If a genuine coordinate rotation is intended, it must be specified as a different action. The difficult issue is the exact determinant limit, not the existence of symmetric finite sets.

## How the newly proved results advance the revision

Use the actual Bergman RKHS and normalized vectors κ_x. For real σ>1 the fiber-averaged operator

    Cσ=Σ_[q] N(q)^(-σ) |X_[q]|^(-1) Σ_(x∈X_[q]) |κ_x⟩⟨κ_x|

is a positive injective trace-class operator, and Tr Cσ=ζ_Q(i)(σ). This genuinely uses all off-diagonal kernel overlaps in its higher moments and determinant. Its signed inverse gives a concrete self-adjoint operator with exact Fredholm/resolvent identity. The analytic small-eigenvalue obstruction proves that this particular determinant is not Xi_Q(i), even up to an everywhere nonvanishing entire factor.

Also retain the independent Gaussian norm operator on the C₄-invariant, mean-zero flat torus, its exact heat trace, and the theta completion. These establish precise arithmetic and analytic identities. They do not prove the fixed-self-adjoint zero identity. The revised article can therefore pursue closure with an explicit sufficient theorem and a tested operator class, while accurately recording that the proposed natural candidate does not yet achieve it.
