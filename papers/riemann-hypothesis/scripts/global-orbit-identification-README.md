# Global Orbit Identification Audit

The global compact-kernel/arithmetic identity is not proved. This addendum
establishes a stronger restriction on the local construction: no fixed-width
self-adjoint completion can have the full faithful arithmetic covariance.

## New Result

For a certified fixed width X, let B_+(z)=Q(eta_+,f_z), B_-(z)=Q(eta_-,f_z),
where f_z=q_X^(-1) exp(izt). The boundary characteristic is

    P_X,theta(z) = (i-z) B_-(z) - exp(i theta) (z+i) B_+(z).

It is entire of exponential type at most X/2, not identically zero, and
P_X,theta(i) = -2i exp(i theta) n_X. Its zeros give the eigenvalues of the
local completion. Jensen's formula supplies a uniform-in-phase O_X(T)
bound on the number of distinct eigenfrequencies below height T.

The faithful arithmetic orbit would require at least c T log T distinct
frequencies. This comparison explicitly invokes Conrey's established
1989 theorem on a positive proportion of simple critical-line zeta zeros.
It does not use a numerical zero list, assume RH, or assume every zero is
simple. The number-theoretic theorem is cited, not claimed as a new DRK
derivation. Distinct frequencies are counted, avoiding a multiplicity error.

Therefore phase selection, compact-coordinate conjugation, or a finite
direct sum of the local operators cannot establish the global identity.
The theorem does not exclude an unbounded-width construction or a different
operator on the full compact kernel tower.

## What Remains

The local synthesis D_X=J_Z C_X q_X^(1/2) uses positivity already proved on
that window. It does not prove all-width positivity. A genuine global
construction must either prove the exact global positive Gram pairings
from an independently constructed compact transport, or first prove the
unbounded arithmetic positivity estimates. Assuming a global positive
square root would be circular.

The note also writes the exact translated-Gram Schur remainder
C-B* A^(-1) B that must be controlled when enlarging a positive block A.
There is no claim that this remainder has been proved positive in general.

## Verification

From the paper's scripts directory:

```sh
python3 -B -m unittest -v test_global_orbit_characteristic
```

The eight tests check the formulas against the independent ordinary-L2
derivative model (q=I), not against an imported arithmetic spectrum.
The infinite zero-count obstruction is analytic, not a numerical extrapolation.

Artifacts:

- `tex/main-global-orbit-identification-audit.tex`
- `pdf/Global_Orbit_Identification_Audit.pdf`
- `scripts/test_global_orbit_characteristic.py`

The existing local construction and other manuscripts remain unchanged.
