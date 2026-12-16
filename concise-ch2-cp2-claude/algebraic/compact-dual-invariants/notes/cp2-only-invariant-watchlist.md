# CP2-Only Invariant Watchlist

This is the companion to the CH2-only watchlist.  It collects terms and
invariant structures that are natural on the compact projective face `CP2` but
are not invariants of the complex hyperbolic face `CH2` in the same sense.

The purpose is to decide whether each item should be:

- omitted from the compact-dual calculus,
- mentioned as a one-sided compact phenomenon,
- replaced by a noncompact shadow, or
- promoted to a two-face invariant after normalization.

## Running List

| CP2-side term or invariant | Why it is not a CH2 invariant | Possible compact-dual shadow |
|---|---|---|
| Positive Hermitian carrier | `CP2` uses a positive definite Hermitian form; `CH2` uses signature `(2,1)`. | Signed Hermitian carrier `h_epsilon` and sign-unified denominators. |
| Global Fubini-Study Kähler class | `CP2` has an integral compact Kähler class; `CH2` has an exact noncompact Kähler form on the ball. | Local signed Kähler potentials and signed radial contrasts. |
| Holomorphic line bundles `O(k)` | These are global positive line bundles on compact projective space. | Kernel powers and determinant characters; noncompact side gives kernel denominators rather than finite section spaces. |
| Tautological Chern connection | The compact tautological line has a unitary connection with Fubini-Study curvature. | Signed tautological connection `alpha_epsilon`, with curvature `d alpha_epsilon = i epsilon omega_epsilon` and closed-cycle phase readouts. |
| Finite-dimensional holomorphic section spaces | Compactness gives finite-dimensional spaces `H^0(CP2,O(k))`. | Compact scalar bands and `K`-type branching; noncompact analogues are reproducing-kernel Hilbert spaces. |
| Borel-Weil compact representation model | `CP2` realizes compact `SU(3)` representations through holomorphic sections. | Shared `K=U(2)` branching and determinant-lock descent. |
| Positive semidefinite Gram cone | Compact packet realization is exactly positive semidefinite Gram data of rank at most three. | Noncompact packet realization uses Hermitian inertia bounded by `(2,1)`. |
| Compact rank strata | Rank drop in a positive semidefinite cone is a compact packet boundary. | Noncompact degeneration includes rank drop plus inertia drop and null radical formation. |
| Global projective line duality | Every line has a positive pole and every positive pole gives a line. | Signed polarity and signed cross-pole volume packets survive, but noncompact pole type splits into positive, null, and negative cases. |
| Orthogonal projection as minimizer | In positive definite geometry, orthogonal projection minimizes Fubini-Study distance to a line. | Signed point-line projection residuals keep the projection formula and determinant residual; noncompact projection changes inertia rather than giving a global minimizer. |
| Cut locus at affine infinity | Compact radial coordinate reaches a finite closing locus. | Noncompact radial coordinate diverges at the ball boundary. |
| Compact affine shell `D_+(u)=1+||u||^2` | In the affine chart this shell grows toward chart infinity rather than vanishing at a boundary. | Signed diagonal shell fibers use `D_epsilon(u)=1+epsilon||u||^2`; the compact shell has no zero locus. |
| Discrete scalar spectrum | Compact scalar bands are discrete `V_{ell,ell}` with Casimir `ell(ell+2)`. | Signed radial Casimir operator gives noncompact analytic continuations, but not a compact discrete `L^2` spectrum. |
| Finite total volume | `CP2` is compact. | Local kernel normalizations and finite packet invariants do not depend on total volume. |
| Integral Chern classes | Compact line bundles have integral Chern classes. | Determinant-lock congruences and central weights are the algebraic shadow. |
| Compact geodesic closure | Projective geodesics close inside compact projective lines. | Complex geodesics in `CH2` are noncompact disks with boundary chains. |
| Global homogeneous polynomial kernels | `B_+(u,v)^k` comes from finite homogeneous polynomial sections. | `B_-(u,v)^{-k}` is a denominator kernel, not a polynomial. |
| Compact line-bundle transition factors | Homogeneous sections on `CP2` transform by line-bundle chart factors. | Signed automorphy cocycle `j_g^epsilon` gives the common endpoint-factor law for compact transition factors and noncompact ball automorphy factors. |
| Antipodal or polar hyperplane compact incidence | Compact polarity has no null exception. | Signed polarity keeps the equation, but noncompact incidence depends on pole sign. |
| Compact rank-one moment map | The usual moment map of `CP2` is represented by positive rank-one projectors. | Signed trace-projector packets and signed moment-map packets extend the formula to nonisotropic `CH2` lines, recovering pair moduli, cycles, commutator spreads, and Hamiltonian components by traces. |
| Positive Fubini-Study curvature tensor | `CP2` has positive complex-space-form curvature, while `CH2` has the opposite sign. | Signed Kähler curvature tensor `R_epsilon`, with common tensor shape and sign factor `epsilon`. |

## First Sorting

Likely to remain one-sided:

- global line bundles `O(k)` as compact positive bundles,
- integral Chern classes,
- finite total volume,
- compact cut-locus geometry,
- compact-only discrete `L^2` spectrum.

Likely to have noncompact shadows:

- compact positive Gram cone -> noncompact inertia cone,
- global projective line duality -> signed polarity with pole-type strata,
- compact cross-pole line duality -> signed cross-pole volume packets with
  determinant-character covariance,
- homogeneous polynomial kernels -> noncompact denominator kernels,
- compact line-bundle transition factors -> signed automorphy cocycles,
- finite-dimensional holomorphic sections -> reproducing-kernel Hilbert spaces,
- compact rank strata -> noncompact rank/inertia/radical strata.
- compact affine shell growth -> signed diagonal shell fibers before compact
  chart infinity is interpreted.

Promoted in the manuscript:

- Fubini-Study pair modulus -> signed pair modulus `eta_epsilon`.
- compact Kähler potential -> signed Kähler potential `phi_epsilon`.
- compact tautological Chern connection -> signed tautological connection
  `alpha_epsilon`, with curvature `i epsilon omega_epsilon` and closed-cycle
  phase readouts.
- homogeneous compact kernel -> normalized compact-dual overlaps `Phi_epsilon`.
- compact diagonal kernel shells -> signed diagonal shell fibers
  `D_epsilon=1+epsilon||u||^2` and shell-free amplitudes `psi_epsilon`.
- compact homogeneous kernel powers -> signed kernel-weight tower
  `K_{epsilon,k}=B_epsilon^(k epsilon)`, with compact homogeneous degree and
  noncompact denominator weight sharing the same integer `k`.
- compact scalar bands -> scalar compact bands `S_ell=V_{ell,ell}` and signed
  radial Casimir labels `ell(ell+2)`.
- compact zonal spherical functions -> signed zonal band kernels
  `Z_{epsilon,ell}=Q_ell(1-eta_epsilon)`.
- compact scalar-band frame decomposition -> stabilizer branching grid with
  `(ell+1)^2` distinct `U(2)` types and full dimension `(ell+1)^3`.
- compact bidegree and scalar-band multiplicities -> rank-two frame Hilbert
  coefficient `c_n(E)=n+1`, with `dim H_n=c_n(E)^2` and
  `dim S_n=c_n(E)^3`.
- compact Bargmann phase conjugation -> shared antiunitary phase-reversal
  calculus, with orientation-reduced packets recording phases modulo complex
  conjugation.
- compact antiunitary orientation sign -> conjugation parity of the `(3,2)`
  rank pair, with real determinant signature `(-1,+1)`.
- compact scalar spherical functions -> zonal band polynomial algebra for
  `Q_ell`, including coefficient formula, recurrence, and product closure.
- compact positive Gram matrices -> finite Hermitian kernel operators, with
  nonnegative compact spectrum, shared trace/minor/determinant invariants, and
  Newton trace-minor closure.
- raw compact Gram matrices -> diagonal Gram-normalized finite operators
  `hat A=R_A^(-1) A R_A^(-1)`, where compact diagonal signs are all `+1` and
  spectra, trace cycles, and principal minors are projective packet data.
- compact normalized three-point spectra -> rank-three characteristic cubic
  packets, where the centered cubic is determined by the sum of pair moduli
  and `Omega+conjugate(Omega)`.
- compact projection residuals -> signed point-line projection residuals
  `Pi_p^epsilon x=x-h_epsilon(x,p)p/h_epsilon(p,p)`, together with Schur
  extension residuals for larger packets.
- compact Hermitian cross-poles -> signed cross-pole volume packets
  `h_epsilon(a boxtimes_epsilon b,x)=nu(a,b,x)`.
- compact rank-one moment map projectors -> trace-projector packets
  `P_z^epsilon`, centered projectors `M_z^epsilon`, closed-cycle traces,
  signed commutator spreads, and signed moment-map packets
  `mu_A^epsilon=i tr(A P_z^epsilon)`.
- positive Fubini-Study curvature -> signed Kähler curvature tensor
  `R_epsilon`, with holomorphic sectional sign `2 epsilon` and Ricci trace
  `3 epsilon g_epsilon`.
- compact line-bundle transition factors -> signed automorphy cocycle
  `j_g^epsilon`, with endpoint-factor cancellation in normalized kernels,
  cycles, and cross-ratios.
