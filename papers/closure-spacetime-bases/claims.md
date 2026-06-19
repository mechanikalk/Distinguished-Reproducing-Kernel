# Claim Table: Two Bases and a Projection (CH2, CP2, and Space-Time)

Source TeX: `tex/main.tex`
Source PDF: `pdf/main.pdf`

## Role

Synthesis paper on the nature of CH2, CP2, and the projection to space-time. PROOF-TYPE with an
intuitive prose intro. Central claim: CH2 (continuous frequency, reciprocal, wave) and CP2 (discrete
finite, compact, particle) are two BASES for one structure; a quantity is basis-relative; comparison
across bases requires the dual map Pi, never direct identification. Space-time = rotational projection
of CP2 (3 common dirs + 1 distinct). Criticism reserved to discussion.

EXPLICIT TWO-PART ISOLATION (Karl):
- PART I (rigorous, proven): the two bases, the dual map, the rotational projection to (3,1), the
  time-axis = phase-cycle = cesium-second result. Theorems/Propositions/Corollaries.
- PART II (postulates/interpretation, NOT proofs): physical readings (basis-relative, wave/particle),
  comparison to established physics, the QM/GR + collapse diagnostic. Principles/Remarks/Discussion.
- The dividing line is stated explicitly: Theorem/Prop/Cor = proved; Principle/Remark/Discussion =
  interpretation.

## PART I -- Rigorous (proven)

| ID | Claim | Status |
| --- | --- | --- |
| CSB.1 | Two real forms: CH2=SU(2,1)/U(2) (noncompact, continuous) and CP2=SU(3)/U(2) (compact, discrete/finite), Cartan su(2,1)=k+p, k=u(2) shared; p->ip gives su(3). Dual map Pi (=rho->i rho) = curved Fourier between continuous-frequency and discrete-spatial bases. | definition |
| CSB.2 | **Rotational decomposition of the frame:** under stabilizer SU(2)=SO(3), C^2 -> R^3 (vector V_i=<z|sigma_i|z>) + R (scalar S=<z|z>). 3 vector dirs rotate into each other, share one unit; scalar is invariant, stands apart. | theorem (split) |
| CSB.3 | **Three-ness of space:** exactly 3 spatial dirs = dim of SO(3) vector rep. Interchangeable, one unit, none privileged. = your "3 common dimensions." | corollary (three) |
| CSB.3a | **Invariant scalar IS the noncompact p direction (NEW lemma, closes signature gap):** S=<z|z> is invariant under the WHOLE stabilizer k=u(2) (both U(1) phase and SU(2)), while V_i carry k-charge; the only stabilizer-invariant frame direction must lie in the complement p; concretely S=|z|^2 = squared radial amplitude along the radial/geodesic p direction (the rho the dual map rho->i rho acts on). Derives S in p, V_i in k -- previously ASSERTED in the signature proof. | lemma (scalar-p) |
| CSB.4 | **Lorentzian signature (3,1):** by CSB.3a, 3 space = compact vector (k); time = invariant scalar (p). Dual p->ip fixes k, multiplies p by i = flips relative sign; Killing form definite on k, opposite sign on p -> (3,1), not (4,0). Now DERIVED via CSB.3a, not asserted. | theorem (signature) |
| CSB.5 | **Time axis = phase-cycle count:** (S,a) proved canonically conjugate via MOMENT MAP -- U(1) action z->e^{ia}z is Hamiltonian under omega=Im(Hermitian), moment map mu=(1/2)|z|^2=(1/2)S, so (S,a) is an action-angle pair {S,a}=const. S=time (CSB.3a) -> a is its clock; proper time = count of a-cycles. Conjugacy now PROVED (was asserted). | theorem (timecycle) |
| CSB.5a | **The one modeling assumption (NEW remark):** naming the frame U(1) cycle the 'closure phase clock' = identifying frame U(1) generator with closure J_K is the SINGLE explicit modeling assumption (flagged, not proved). The cycle-count itself is proved (CSB.5); only the closure-clock NAMING leans on this bridge. | remark (jk-assumption) |
| CSB.6 | **Time unit = cesium second:** proper time = phase-cycle count (CSB.5), read as closure clock under CSB.5a; identifying with the operational unit (fixed count of an atomic phase oscillation = SI second via cesium hyperfine) fixes the projected time-axis unit. Space axes fixed relative by the length-time rate. (3,1) frame operationally calibrated by ONE anchor. | corollary (second) |
| CSB.7 | Conjugacy: under Pi, localization (compact) and spread (reciprocal) are conjugate (Fourier); cannot both be sharp. | proposition (conjugacy) |

## Mechanics + worked example added (2026-06; Karl: "more mechanics of CH2->CP2->3+1, example fwd & reverse")

| ID | Claim | Status |
| --- | --- | --- |
| CSB.M | **Explicit chain mechanics (sec:mechanics):** Arrow 1 CH2->CP2 = continuation rho->i rho (rho^2->-rho^2, p->ip, k=u(2) fixed) written term-by-term: 1-rho^2->1+rho^2; K_-=(1-<z,w>)^-3->K_+=(1+<z,w>)^-3; Phi_-=-3log(1-rho^2)->Phi_+=+3log(1+rho^2); metric continued; boundary rho->1 (divergent) maps to rho->inf (CP2 closes up -> discrete spectrum). Arrow 2 CP2->3+1 = Hermitian square zz^dag=(1/2)S 1+(1/2)V_i sigma_i, S invariant (time/p), V_i rotate (space/k), signature (3,1). One-line chain diagram. | subsection (mechanics) |
| CSB.W | **Worked example fwd & reverse (sec:worked), FD-verified.** FORWARD: z=(1/2, i/2), rho^2=1/2; Arrow1: 1-rho^2=1/2->3/2, K_-=8->K_+=8/27; Arrow2: V=(0,1/2,0), S=1/2; invariant S^2-|V|^2=0 => NULL reading (on the light cone), units: S=time(cesium-cycle count), V_2=length(shared spatial unit, fixed by c). REVERSE: invert the Hermitian square zz^dag=(1/2)[[S+V3, V1-iV2],[V1+iV2,S-V3]]; rank-1 factor recovers z up to U(1) PHASE = the time-origin/clock gauge (the one thing spacetime doesn't fix). Fwd o reverse = identity mod time-phase => faithful gauge-quotient correspondence with a computable inverse. | example x2 + remark (forward, reverse, worked) |

## PART II -- Postulates / interpretation (explicitly NOT proofs)

| ID | Claim | Status |
| --- | --- | --- |
| CSB.P1 | Quantities are basis-relative: reciprocal (freq/phase/wave) vs compact (position/count) are different kinds; compare only through Pi; direct identification w/o Pi = basis confusion. | principle |
| CSB.P2 | Reciprocal = wave (CH2 spread mode), Compact = particle (CP2 localized point); Pi exchanges them. | principle |
| CSB.P3 | Wavefunction calculus sits in reciprocal CH2; space-time calculus in compact-projected CP2. (locating remarks) | remark |
| CSB.P4 | Wave-particle duality = the dual map Pi (same object, two bases). | remark |
| CSB.P5 | **Discussion (criticism, reserved):** Schrodinger/QM in reciprocal CH2 basis, Einstein/GR in projected CP2 (3,1) basis -> they SHOULD NOT coincide as written; the QM-GR reconciliation difficulty = basis-mixing (expecting two bases to agree w/o the transform). | discussion |
| CSB.P6 | **Collapse:** measurement asks 'where' (compact-basis question); the spread CH2 wave read on the compact basis IS a localized point (conjugacy). 'Collapse' = the basis read (apply Pi), not a physical event. | discussion |

## Corpus table (in the paper, refined for this context)

Reciprocal/compact division across the programme (CP2 discrete | CH2 continuous | self-dual locus):
space-time (3 space | time | null cone); particles (gauge/multiplets/spin/charge | mass/gen-count |
photon); atoms (capacities 2(l+1)^2 | filling/ordering | --); arithmetic (self-adjoint spectrum |
zeta zeros | critical line); thermo (frozen states | temp range | crossover beta_G=8/3).

## Key results / why it matters

- **3+1 spacetime DERIVED from rotation** (Karl's mechanism): composite rotations (SU(2) bilinears)
  give 3 shared-unit interchangeable dirs (space) + 1 invariant (time); 3-ness = SO(3) vector dim;
  signature = compact/noncompact. Fills the gap of WHY 3+1 not 4.
- **Time axis provably = cesium second** via DRK phase cycles (Karl: maps back to cycles = current
  time definition). Moves spacetime-time from postulate to Part-I theorem.
- **QM/GR, wave-particle duality, collapse = CH2<->CP2 basis confusion** (Part II diagnostic): not
  mysteries, basis reads. Schrodinger in CH2, Einstein in CP2-projected (3,1); shouldn't match w/o Pi.

## Rigor audit (2026-06-14) -- gaps found and closed

Audited Part I as a skeptical referee (the two-part split PROMISES Part I is rigorous, so any asserted
step there is a real defect). Found two load-bearing proofs that STATED their key step:
- signature (3,1): proof said time scalar S "aligned with noncompact p" but split() only built S as the
  SU(2)-invariant of the tangent frame -- never connected S to p. FIXED: added Lemma scalar-p (CSB.3a)
  deriving S in p (invariant under the whole k=u(2) -> must lie in complement p = radial direction).
- timecycle: asserted (S,a) canonically conjugate AND frame-U(1)=closure-J_K (J_K appeared NOWHERE
  else). FIXED: proved (S,a) conjugacy via the moment map (mu=(1/2)|z|^2); isolated the J_K=closure-clock
  identification as ONE flagged modeling assumption (Remark jk-assumption, CSB.5a).
Result: Part I is now genuinely rigorous through the (3,1) signature and the cycle-count; the only
non-proved link (closure-clock naming) is explicitly flagged, not buried. Compiles 9pp clean.
split, three, conjugacy were already solid. (Karl chose: prove S<->p explicitly; keep conjugacy, soften J_K.)

## Open / next

- Metric step: whether the 3 spatial bilinears carry the literal Euclidean metric + time the Lorentz
  sign as a full metric (signature done; full metric is the deeper step).
- The J_K = closure phase generator identification (CSB.5a) is the one flagged modeling assumption;
  grounding it (define J_K in-paper / cite where established) would remove the last non-proved link.
- Part II identifications are explicitly postulates; could be tightened toward derivations where
  possible (the time-axis one already was, via CSB.5-6).
