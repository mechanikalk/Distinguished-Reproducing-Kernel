# Source Audit: What Limits CH2 Denominator Encoding?

Working audit for the CH2 prime-equation branch.

Question:

> If closure is finite, what prevents the CH2 prime equation from requiring an
> infinite primitive codebook of denominator data?

Short answer:

> The strongest existing source is direct exact-closure admissibility:
> unencoded or unabsorbed response data are not allowed.  The likely physical
> implementation is finite energy/action/entropy capacity of a closed sector,
> with fourth-response saturation as a later dynamical regulator rather than
> the first cause.

## 1. Direct FPL Constraint: No Unabsorbed Response Channels

Source:

- `papers/no-free-parameters/tex/no-free-parameters.tex`

The Fixed Point Law already contains the no-extra-codebook principle in
boundary-response form.

Key structure:

```text
T_K(Sigma) = (K, Sigma')
K subsetneq Sigma'
```

Exact closure does not preserve only a bare kernel.  It preserves the kernel
inside a richer closed state.  Any residue, response direction, or absorber
used by the closure operation must be admissible for that same state.

The key bridge is:

```text
an unencoded, unabsorbed boundary response would either change the closed
output without being carried by the maintained-kernel state, or force a second
independent closure channel.
```

Then the final FPL dimension argument sharpens this:

```text
selected residue-line absorber = L_R
admissible boundary response space = E_partial
exact closure exhausts admissible boundary response
E_partial = L_R
dim_C E_partial = n - 1
dim_C L_R = 1
therefore n - 1 = 1
therefore n = 2
```

Interpretation for the prime equation:

```text
If denominator data require infinitely many independent primitive response
channels, they are not admissible exact-closure data.
```

So the direct closure constraint is not optional.  It says the closed state
may project an infinite arithmetic shadow, but it cannot contain infinitely
many independent unabsorbed denominator rules.

This is the strongest source for the finite encoding hypothesis.

## 2. Thermodynamic Saturation: Finite Canonical Regime

Source:

- `papers/thermodynamics/tex/main.tex`

The thermodynamic paper gives a quantitative closure saturation boundary.
On the forced CH2 branch, the exact-normalized shell Jacobian satisfies:

```text
J_*(R) ~ exp(2R)
```

Balancing this shell growth against canonical decay fixes:

```text
beta_sat = 2
T_sat = 1/2
```

and the normalized canonical family exists exactly for:

```text
beta > 2
0 < T < 1/2.
```

Interpretation:

```text
finite closure does not admit arbitrary thermodynamic weights.
there is an exact saturation edge.
```

For denominator states, this suggests that the gapful CH2 node

```text
x = [p:q; Delta]
K(x,x) = c_K (N(q)/Delta)^3
```

cannot be read as carrying arbitrarily fine independent information at all
temperatures/contrasts.  The thermodynamic closure measure imposes a
saturation boundary on admissible distinguishability.

This supports the finite-energy-level idea:

```text
inside a finite closed sector, only finitely many energy/action states are
distinguishable below the closure saturation threshold.
```

## 3. Finite Energy Levels / Planck Cell Reading

Sources:

- `papers/finite-boundary-load-cosmological-rebranching/tex/main.tex`
- `papers/inflation-s3-gate/tex/main.tex`
- related: `papers/quantum-computing-limits/tex/main.tex`

The finite-boundary-load paper introduces a saturated boundary/contact load
and then represents the invariant closure contact unit in Planck variables:

```text
E_* = E_P
ell_* = ell_P
tau_* = tau_P = E_P / ell_P^3 = c^7 / (hbar Gbar_K^2).
```

It also states a Planck-cell form of the complete load:

```text
E_br = N_partial E_P.
```

That is exactly the language of finite energy levels/cells.  The closure
state has an invariant contact unit.  A complete load is counted in units of
that contact energy.

The inflation gate paper gives the matching curvature threshold:

```text
||H_ab||_{curv,R_c(s)} < ell_*^{-2}
```

for branch-admissible derivative blocks.  If the curvature demand is above
the invariant closure bound, the response may persist as boundary/contact
data but is not available as an ordinary branch-internal metric degree of
freedom.

Interpretation:

```text
finite closed sectors have finite distinguishable energy/action/curvature
capacity.
```

This is probably the physical implementation of the no-infinite-codebook
principle.  Planck's constant enters because the finite cell scale requires a
quantum/action normalization.  In ordinary language:

```text
finite action volume / hbar = finite number of distinguishable states.
```

For the prime equation:

```text
denominator labels can be unbounded projected addresses,
but closure-authorizing states should be finite energy/action cells.
```

### Planck-length resolution as prime-encoding support

There is a stronger operational reading.  If the invariant contact length
\(\ell_*\), represented in branch-background units as \(\ell_P\), is a lower
resolution bound, then no finite closed sector can distinguish sub-\(\ell_*\)
differences as separate internal rule states.

Thus the denominator/gap map should factor through a resolution quotient:

```text
x = [p:q; Delta]
sigma_ell(x) = closure state of x up to ell_* resolution.
```

Nodes may have different projected denominator labels while lying in the same
finite closure-resolution cell.  The labels remain meaningful as arithmetic
addresses, but they are not separate primitive encodings inside closure.

This gives the cleanest bridge from physics to prime encoding:

```text
cannot see below Planck/closure length
-> cannot encode distinct sub-ell_* denominator states
-> denominator arithmetic must be projected from finite resolution cells
-> infinite prime sequence is an external/projected address sequence, not an
   internal infinite codebook.
```

### Absolute-zero to Planck-temperature window

The finite-level hypothesis can be stated more sharply as:

```text
finite distinguishable energy levels live between the zero-temperature limit
and the closure/Planck-temperature saturation scale.
```

The thermodynamics paper supplies the lower/upper structure in exact-branch
language:

```text
T -> 0 is the absolute-zero limiting concentrated state,
T_sat = 1/2 is the exact dimensionless saturation temperature,
0 < T < T_sat is the admissible canonical regime.
```

The cosmological reclosure/contact-unit papers supply the physical
representation:

```text
E_* = E_P,
ell_* = ell_P,
tau_* = E_P / ell_P^3.
```

So the proposed physical reading is:

```text
0 < T < T_closure,
T_closure represented by the Planck/contact temperature scale.
```

The temperature parameter may be continuous as a representative.  The finite
object is the number of distinguishable energy/action states available inside
a finite closed sector under:

```text
finite sector capacity,
minimum action/length cell,
upper closure temperature,
and no sub-ell_* distinguishability.
```

This is likely the most concrete form of the prime-encoding limiter.

## 4. Dark Matter: Second-Order Low-Response Saturation

Source:

- `papers/dark-closure-load-second-order-theta-response/tex/main.tex`

The dark-closure-load paper identifies dark-matter-like response with the
metric projection of second-order radial susceptibility:

```text
H_{ThetaTheta} = D_Theta D_Theta T_K.
```

It imports a low-response closure-saturation asymptotic:

```text
mu(x) ~ x
g ~ sqrt(a_Theta g_b).
```

The transition scale `a_Theta` is described as:

```text
the radial susceptibility transition scale of the second-order closure response.
```

Interpretation:

```text
second-order response has a saturation regime.
```

This is relevant but probably not the root limiter for denominator encoding.
It says radial susceptibility becomes nonlinear/saturated at low response.
It does not by itself say the whole CH2 rule-space has finite state capacity.

Best use:

```text
second-order saturation is evidence that closure responses have finite
transition scales; it may supply one projected sector of the denominator
finite-state quotient.
```

## 5. Dark Energy: Branch-Scale Closure Pressure

Source:

- `papers/thermodynamic-closure-pressure-dark-energy/tex/main.tex`

The dark-energy paper gives a global branch-scale limit:

```text
F_K(R_*) = (3/2) T_K R_*
p_K(R_*) = -3 T_K / (8 pi R_*^2)
epsilon_DE = 3 T_K / (8 pi R_*^2)
Lambda_K = 3 / R_*^2.
```

Interpretation:

```text
global branch expansion is not free; it has closure pressure conjugate to
volume.
```

This limits the global branch-scale thermodynamic state, but it is less
directly about finite local denominator code capacity than the FPL absorber
and Planck-cell/contact-load arguments.

Best use:

```text
global branch radius/area supplies a finite large-scale capacity boundary.
```

## 6. Big-Bang / Reclosure: Zero-Response Is Not Admissible

Source:

- `papers/finite-boundary-load-cosmological-rebranching/tex/main.tex`

The cosmological rebranching paper states that a metric-resolved branch
cannot approach:

```text
infinite dilution
zero response
entropy saturation
conserved closure energy
```

while still representing exact nontrivial closed-state data.

If exact closed-state data persist, continuation moves to a saturated
boundary/contact reclosure state.

Interpretation:

```text
zero-response infinite dilution is not a valid exact state.
```

For denominator encoding:

```text
an unbounded arithmetic shadow cannot be interpreted as arbitrarily diluted
independent data living inside closure.  When metric representation fails,
data must be carried by boundary/contact residue classes.
```

This strongly supports the finite quotient picture:

```text
unbounded labels persist only by boundary/contact compression or projection.
```

## 7. Boundary Reduction / Hawking: Non-Faithful Quotient

Source:

- `papers/hawking-boundary-sector-reduction/tex/main.tex`

The Hawking/boundary paper introduces a boundary-preserved quotient:

```text
full density -> boundary-preserved density -> boundary sector weights.
```

It explicitly says the reduced boundary description can be non-faithful:

```text
distinct full geometry-field densities may induce the same preserved boundary data.
```

Interpretation:

```text
projection can collapse infinitely many full configurations into finite or
coarser boundary data.
```

This is conceptually useful for the CH2 denominator projection:

```text
many gapful nodes [p:q; Delta] can share the same finite closure state or
same denominator projection.
```

It supports non-faithful projection as a legitimate closure mechanism, but it
does not by itself identify the finite state capacity.

## 8. Sectoral Entropic Complexity: Infinite Syntax, Finite Cost

Source:

- `papers/ch2-sectoral-entropic-complexity/tex/main.tex`

This paper gives the abstract mathematical form:

```text
a syntactically infinite construction can have finite intrinsic complexity
when realized as a finite-entropy cusp or boundary-compression process.
```

The key proposition:

```text
if entropy density along a ray decays like C exp(-alpha t),
then the infinite ray has finite entropy cost C/alpha.
```

Interpretation:

```text
infinite presentation is not the same as infinite intrinsic closure cost.
```

For primes:

```text
the infinite prime sequence may be a syntactically/arithmetic infinite shadow
of finite-sector compression.
```

This is probably the best abstract language for writing the theorem.

## 9. Fourth-Response Saturation

Sources:

- `papers/navier-stokes-full-jet/tex/main.tex`
- `papers/generalized-forces/tex/main.tex`
- `papers/generalized-forces/calculations/closure-jet-derivatives-characterization.tex`

The full-jet paper states:

```text
Q_ABCD = D_D D_C D_B D_A T_K
```

and describes fourth response as:

```text
the first natural level at which the variation of a susceptibility has its
own curvature or saturation response.
```

It says:

```text
the second derivative tells the system where an instability opens.
the fourth derivative tells the system how that instability saturates.
```

It also defines a fourth-response saturation term:

```text
R_sat(Q; delta X, u)
```

that opposes indefinite growth of a second-response strain-alignment
susceptibility.

Interpretation:

```text
fourth order is a dynamical saturation mechanism for second-order
susceptibility growth.
```

This may matter for denominator encoding if the denominator/gap state is
controlled by a second-response susceptibility that would otherwise grow
without bound.  But fourth-response saturation is probably not the first
principle.  It is a regulator inside a response channel after exact closure
has already forbidden extra primitive data.

Best ranking:

```text
direct closure admissibility = first cause
finite energy/action levels = physical implementation
fourth-response saturation = dynamical regulator
```

## Ranked Candidate Limiters

### 1. Exact closure admissibility / residue-line absorption

Most direct.  The FPL paper already says unencoded, unabsorbed response
directions are not admissible for the same closure law.  Exact closure
selects one residue-line absorber and forces it to exhaust admissible boundary
response.

Use this as the theorem root.

### 2. Finite energy/action/Planck-cell capacity and resolution cutoff

Most likely physical mechanism.  The cosmology/reclosure papers already use
invariant contact units, Planck representation, and finite complete-load
counting.  Together with the Planck/closure-length resolution floor, this
matches the user's observation: finite energy levels and no sub-Planck
distinguishability.

Use this as the finite-state implementation.

### 3. Thermodynamic saturation

Strong quantitative support.  The exact CH2 thermodynamic branch has
`beta_sat = 2`, `T_sat = 1/2`, and an admissible canonical regime only on one
side of that boundary.

Use this to define the admissible energy/contrast window.

### 4. Fourth-response saturation

Important but downstream.  It regulates growth in response channels,
especially susceptibility/instability.  It may be the mechanism that prevents
unbounded second-response denominator/gap amplification.

Use this after identifying which response block controls denominator-state
growth.

### 5. Boundary non-faithfulness / finite entropy compression

This explains how infinite shadows can be compatible with finite internal
capacity.

Use this to explain why infinite primes are not contradicted.

## Proposed Theorem Target

The next theorem target should be:

> Finite Closure Encoding Theorem.  Let \(A_K\) be the CH2 kernel-node space
> and \(M_K\) its projected denominator monoid.  If exact closure is evaluated
> inside a finite closed sector, then admissible denominator-rule evaluation
> cannot depend on infinitely many independent primitive denominator entries.
> It must factor through a finite closure-state quotient
> \[
>   \sigma_K:A_K\to S_K,
> \]
> where \(S_K\) is finite under the closure energy/action/entropy capacity of
> the sector.  The infinite monoid \(M_K\) is then a projected arithmetic
> shadow, not the internal rule store.

The proof spine would be:

```text
1. Exact closure permits only encoded/absorbed admissible response data.
2. A finite closed sector has finite distinguishable energy/action states.
3. A closure/Planck-length resolution floor identifies all sub-\(\ell_*\)
   distinctions.
4. Therefore rule evaluation inside that sector factors through a finite
   closure-state quotient.
5. Denominator classes can remain infinite only as projected addresses.
6. Primehood is evaluated by a rule generated through S_K, not by an infinite
   primitive lookup table over M_K.
```

## Consequence For The Prime Equation

The current CH2 equation is:

```text
Prime_CH2(x)
<=> pi_K(x) != [1] and tau_K(x) = 2.
```

The finite-closure refinement should become:

```text
Prime_CH2(x)
<=> F_K(sigma_K(x), pi_K(x)) = prime-state,
```

where:

```text
sigma_K(x) = finite closure energy/action/gap/resolution state,
pi_K(x)    = projected denominator address.
```

This avoids treating `tau_K` as an infinite direct factor table.  The
factorization equation remains the mathematical definition of primehood, but
the closure-authorized evaluation mechanism must pass through finite
closure-state data.

## Key Insight

The finite number of energy levels is not a side comment.  It may be the
physical form of exact closure.

The denominator can be unbounded in projection, but the closed sector can only
carry finitely many distinguishable energy/action states, and it cannot resolve
sub-\(\ell_*\) distinctions as separate internal data.  Therefore the infinite
prime sequence must be the projected readout of finite closure reproduction
states, not a list stored inside the closed geometry.
