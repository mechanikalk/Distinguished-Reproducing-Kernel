# Joint Gram Identity

This calculation retains the arithmetic form from the RH contractivity
audit. It does not assert a completed RH proof or a constructed compact-kernel
arithmetic intertwiner.

- `main-joint-gram-identity.tex`: proofs, exact matrix formulas, results, and
  the remaining compact-kernel construction.
- `audit_joint_gram.py`: independent NumPy diagnostic for `0 < X < log(13)`.
  The fixed edge packet includes all Gaussian prime powers in that range.
- `test_joint_gram.py`: twelve structural and independent integration tests.
- `joint_gram_results.json`: the recorded run at `X = log(10)`.

Run with a Python environment containing NumPy:

```sh
python3 -B audit_joint_gram.py --dimensions 2 4 8 12 18 24 48 96 192 --json joint_gram_results.json
python3 -B -m unittest -v test_joint_gram.py
```

The script does not use arithmetic zeros or enforce positivity. Its Gamma
matrix includes the entire Fourier-frequency range analytically; only an
exponentially convergent resolvent correction is truncated, with an explicit
analytic tail bound. That bound does not certify floating-point evaluation
or account for the untested infinite complement of the sine basis.

The TeX proves an actual positive factorization for all smooth functions on
support widths at most `1/8`. Those widths are prime-free. The larger
`log(10)` window includes nonzero norm-9 inert adjacency; `log(9)` puts that
edge exactly on the support boundary and does not exercise its cross term.

No coefficient maps from the compact tensor-grade kernel to the full
arithmetic Gram block have yet been derived. An abstract factorization or
Hilbert-space embedding is not claimed to be that missing map.
