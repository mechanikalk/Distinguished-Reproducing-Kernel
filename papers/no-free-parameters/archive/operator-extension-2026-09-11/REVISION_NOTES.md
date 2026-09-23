# Revision notes: FPL operator extension

September 11, 2026.

## Preserved baseline

The author requested an extended version while preserving the existing manuscript. The 14-page geometry-and-kernel version in `../fpl-geometry-proposed/` is unchanged and separately archived. This new version is 25 pages, with its own filename, source folder and delivery archive.

The geometric argument retains the simultaneous C1-C7 test, the distinct real vertical phase line and complex horizontal response, the quadratic periodic-return and cyclic-exhaustion theorem, the rank-one comparison, and the homogeneous Kähler recognition theorem. The compact-dual source is unchanged: determinant compatibility identifies the weight-three signed pair, and explicit section norms prove reproduction. Those results retain their stated representation and coverage qualifications.

## New calculations

1. **Local comparison and phase.** The normalized signed overlap determines contrast, exact flat gradient and Hessian, the intrinsic origin Hessian `3g/4`, and the distance profiles `3 log cosh(r/2)` and `-3 log cos(r/2)`. On the compact branch, contrast is infinite and phase undefined at orthogonal lines. The phase connection is obtained by differentiating the first endpoint before taking the diagonal. Its curvature is `F = 3 omega_h = (3/2) omega_g`; frame changes preserve this global curvature. This calculation distinguishes the connection from the full differential of a scalar pair phase.

2. **Section projection and density evolution.** Exact kernel composition yields an orthogonal section projection. Squared normalized overlap yields a separate positive density operator `M`, with invariant measures `nu_- = (2/pi^2) D_-^(-3) dV` and `nu_+ = (20/pi^2) D_+^(-3) dV`. Both endpoint integrals equal one. The operator preserves probability and contracts every `L^p`, including the endpoints; it is self-adjoint on `L^2`.

3. **Actual nonconstant response and composition.** On the compact dual, `a([v]) = |v_0|^2 - 1/3` is an eigenfunction with eigenvalue `1/2`. This gives a normalized family with an explicit first response and zero second response. Operator powers provide discrete evolution. The bounded Poisson interpolation `exp(t(M-I))` gives a positive, mass-preserving semigroup; its parameter is an application count, with no physical time scale inferred.

4. **Entropy and stationary densities.** Jensen's inequality proves entropy monotonicity relative to the invariant measure, with absolute-integrability conditions stated. The unique compact stationary probability density is `1/10`. No stationary probability density exists on the noncompact branch for this overlap operator. The proof requires only initial `L^1` integrability: stationarity bounds the density by one, and zero Jensen variance forces it to be constant.

5. **Thermodynamic compatibility.** For the diagnostic measure family `mu_p = C D^(-p) dV`, the partition function, mean energy and variance are exact, with integrability `3 beta/2 - p + 1 > 0`. Invariant volume has `p=3`; the thermodynamics manuscripts use `p=4`. The latter is an additional carried weight, whose selection is not established by a normalization constant. Fixed-measure Gibbs entropy gives `dU = T dS`; subtracting `2 log T` changes the identity to `dU = T dS_* + 2 dT`.

6. **Density transport and its restriction.** With `w=D^(-1)`, the isometry `rho -> w rho` conjugates the density operator from `L^1(mu_*)` to `L^1(nu_-)`. Direct integration of the unmodified overlap against `mu_*` diverges. The conjugated evolution is normalized and preserves composition, but its inherited monotone quantity is `H_mu[rho] - (2/3)<E>`, not raw entropy without additional energy control. The two density representations have Gibbs parameters shifted by `2/3`.

7. **Reference-point transition.** The transition from the origin is uniform Euclidean ball probability volume. Relative to `mu_*`, it is exactly the normalized Gibbs density at `beta=8/3`, matching the thermodynamic crossover. It is not stationary under this operator. A Gibbs equilibrium would require a different state evolution justified within the joint construction.

8. **Whole-state response and admission.** The local chart preserves the datum `T_K(Sigma) = (K, Sigma')`, both proper-carriage conditions, and predecessors under the same update. There is no requirement `Sigma` be a proper subset of `Sigma'`. Fixed-chart first, second and third derivatives, the finite-increment Taylor formula, displaced first response, and nonlinear-readout chain rule are distinguished. Higher derivatives of the constructed bounded linear operators vanish; a nonlinear observable can still have a nonzero second response.

9. **Compact predecessor histories.** The exact two-step overlap is `(1+9t+9t^2+t^3)/56`. Its positive minimum supplies a two-step contraction factor `23/28` on zero-mass densities. Applying that bound to arbitrary finite predecessor chains proves that every admitted compact probability-density domain with predecessors under this autonomous operator consists only of the constant density. This tests admission and forward production together. It does not exclude the compact dual as an auxiliary section representation, or show that a constant density has no content beyond the kernel.

10. **Integrated presentation and references.** The abstract, introduction, scope and conclusion now describe the operator extension. Added references connect the calculations with the response and thermodynamics manuscripts, Berezin kernel calculus and the geometry of phase connections. No ORCID or separate unitarity discussion was added.

## Mathematical scope

The requirements act in conjunction on the same candidate kernel, operator, states, history and response. The new calculations do not turn the paper into a chain in which each requirement must independently select the geometry.

The established geometric conclusions concern the stated rank-one comparison and homogeneous common-response classes. The determinant theorem identifies the signed kernel once its geometric representation is identified. The new operators and measure transport are explicit constructions within that representation.

The remaining questions are unrestricted geometric coverage, selection of the determinant representation and carried weight by closure, and construction of a complete produced state with admitted history. The whole-state chart is a specification of what must be calculated, not a proof that an arbitrary content map is generated by the kernel. The scalar overlap discards endpoint phase; assigning its density action, the section projection and the phase connection to whole-state content requires the common construction.

No-stationarity on the negative branch is a result about this particular overlap evolution. It is not a nonexistence result for whole-state closure or for nonstationary predecessor histories. The compact predecessor theorem is stronger than a stationary-density classification, but concerns that autonomous compact density component.

## Version record

The original source/PDF and earlier delivery remain unchanged. The new working folder and source archive are separate. No remote publication action was taken.
