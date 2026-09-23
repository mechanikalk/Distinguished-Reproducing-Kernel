# Compact-Kernel Local Orbits

This note constructs the full infinite local response in the actual compact
section tower, at the already certified widths X=1 and X=2. It does not
identify a global kernel-determined arithmetic transport.

## Proven Construction

- Grade n is H^0(CP2,O(3n)), with normalized coherent kernel pairing
  <k_Z,n,k_W,n> = <Z,W>^(3n). Grade zero is omitted from the two chains.
- Orthogonal homogeneous vectors Z and W give orthogonal chains J_Z and J_W.
- D_X = J_Z C_X q_X^(1/2), E_X = J_W C_X M_X^(1/2), F_X = D_X + E_X.
- Full Gram identities hold, with E_X*D_X=0 grade by grade. No off-diagonal
  entries of q_X are removed. The square root is justified only at widths
  with an independent all-mode positivity proof.
- A_X,theta = D_X S_X,theta D_X^(-1), with the transported self-adjoint
  domain. An explicit Cayley completion and rational strong-limit formula
  define the orbit without supplying desired eigenvalues.
- For the faithful packet supported in [-1/4,1/4], the arithmetic covariance
  agrees for |t|<X-1/2. All local derivatives agree for all boundary phases.

The choice of homogeneous frame and sine-index-to-grade dictionary is an
embedding choice, not a uniqueness theorem from compact geometry. The
unweighted sum of all diagonal kernels diverges; the construction uses a
Hilbert direct sum with square-summable coefficients instead.

## Exact Continuation Test

The resolvent difference is rank one. For phases 0 and pi,

    integral_0^infinity exp(-t) [C_X,0(t) - C_X,pi(t)] dt
      = M(1)^2 / ||q_X^(-1) exp(-t)||_Q^2 > 0.

At X=1 the certified interval, rounded outwards, is
[0.0232613, 0.1509956]. Both phases obey reflection symmetry and full local
closure. Thus these properties do not choose the arithmetic continuation.
Phase zero has a positive central spectral atom and is excluded from the
all-time faithful arithmetic identity. This does not validate phase pi.

## Reproduction

From the paper's scripts directory, use Python with NumPy and python-flint:

```sh
python3 -B compact_kernel_orbit.py --json compact_kernel_orbit_certificate.json
python3 -B -m unittest -v test_compact_kernel_orbit
```

The input `response_deficiency_certificate_refined.json` is the saved
all-mode deficiency certificate. Its source hash is included in the new
certificate. It is consumed, not recomputed, by the new script. The new
Arb calculation includes every omitted faithful-product factor. The
floating-point 32-mode embedding test is explicitly separate from that
certificate and is not an approximation to the infinite orbit.

The independent periodic/antiperiodic derivative test checks the resolvent
sign in ordinary L2; its elementary frequencies are not arithmetic inputs.

New artifacts:

- `tex/main-compact-kernel-local-orbits.tex`
- `pdf/Compact_Kernel_Local_Orbit_Construction.pdf`
- `scripts/compact_kernel_orbit.py`
- `scripts/test_compact_kernel_orbit.py`
- `scripts/compact_kernel_orbit_certificate.json`

Existing manuscripts and calculations are unchanged. The remaining problem
is compatible transport at unbounded widths, or a native global orbit
identity independently proving the full arithmetic covariance.
