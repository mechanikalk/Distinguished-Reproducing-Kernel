Current standalone revision and build/check instructions: [Casimir intertwiner](../casimir-intertwiner.md).

# Kernel-Derived Casimir Intertwiner

This note constructs an explicit geometric transport. It does not assume
an arithmetic Gram isometry or claim RH.

## Derived Identities

- The boundary factor is `p=(1-|z|^2)/|1-<z,omega>|^2`, obtained directly
  from the normalized boundary limit of `K_-=(1-<z,w>)^-3`.
- For `B=log(p)`, the normalized scalar Casimir gives `C_- B=-2` and
  the inverse-metric contraction of `dB` with itself is 1.
- Averaging `p*h(2 log p)` over the boundary defines `P h` and gives
  `C_- P h = P (4 h''-h)` on smooth scale data.
- The radial integral is evaluated explicitly in the TeX note. It has
  no finite radial cutoff. Its kernel is even in the scale variable.
- For smooth compactly supported `h`, `P h` belongs to radial L2 if and
  only if `integral h=0`. On that space it belongs to every Casimir-power
  domain. Nonzero mean gives an `exp(-r)` tail with infinite radial norm.

## Arithmetic Identification

The existing faithful packet has integral 1, so its raw boundary transport
fails Hilbert membership. Odd data are also lost, including nonzero tests
with certified positive arithmetic norm. Thus this map is not the missing
arithmetic `D`.

The note also proves that a global Gram-preserving quadratic intertwiner
would suffice to bound the faithful covariance through a cosine family.
That result does not require a first-order intertwiner. The bare radial
Casimir, even in countably many orthogonal copies, cannot realize it:
its continuous spectrum cannot supply the required arithmetic spectral
atoms. This does not exclude a separately derived arithmetic coupling
that changes the spectral realization.

## Verification

From this directory, using Python with NumPy:

```sh
python3 -B -m unittest -v test_casimir_boundary_transport
```

Fourteen tests cover kernel normalization, logarithmic derivatives, chain
rule, independent sphere quadrature, Mellin/spherical matching, both signed
Casimir equations, odd-data loss, operator intertwining, the radial measure,
and threshold tails. No prime table or zero ordinates are used. Numerical
checks are regression diagnostics, not interval certificates or substitutes
for the proofs.

Source: `../tex/main-casimir-boundary-intertwiner.tex`.
PDF: `../pdf/Kernel_Derived_Casimir_Intertwiner.pdf`.
