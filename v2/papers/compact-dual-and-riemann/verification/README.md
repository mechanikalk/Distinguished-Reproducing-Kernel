# Verification for the two articles and the diagonal moments note

The manuscripts give the internal mathematics before the external
identifications. The separate section review and referee report refer
to an earlier revision and retain its section numbers.

## Reciprocal action, the starting weight and the two children

The [reciprocal return](../../../../concise-ch2-cp2-rh/reciprocal-return/README.md)
supplies the new results in the selection article, the arithmetic
section of the Riemann article and Part I of the companion note.
Both public entries retain the original datum.

* `rr_direct` derives the arithmetic array independently of the older
  compact weights. In particular `rr_step_view_iff` uses the parent
  and child rows. It does not use the initial weight or contact test.
* `rr_same_iff` characterizes the array whose first successor also
  reproduces its starting row. For this array `rr_either` identifies
  the unique base witness reaching either child.
* `rr_return` compares the arithmetic array to the compact diagonal
  and to a shifted array. The two arrays have the same first action.
  Only at the unit does it reproduce the shifted base. The closed
  model is checked separately by `rr_model`.

Run from the v2 workspace with the prepared native project.

```sh
python3 -B ../concise-ch2-cp2-rh/reciprocal-return/check_return.py
python3 -B ../concise-ch2-cp2-rh/reciprocal-return/test_return.py
python3 -B ../concise-ch2-cp2-rh/reciprocal-return/check_return.py --replay
```

The analytic continuation by corrected moments, the Gaussian transform
and the comparison of normalizations are external calculations. The
formal phase identity is documented in the companion note's Appendix B.

## Selection and the degree in Appendix B

[`SelectionRigidity.lean`](SelectionRigidity.lean) assembles the earlier
results for the same solution at each unit. The input to
`selection_rigidity` is exactly the input of `polar_select` at
`4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. The proof takes the frame
from `rax_solution_iff` and `au_criterion`. No degree, chart, field,
distinctness of names or additional return law is required as input.

The four comparisons in `SelectionTests` have different roles.

* `hs_exact_repeat` keeps the observation fixed when recovering the
  relation from either graph. The earlier `rret_replay` and `rax_counter`
  concern supplying an exponent again. Those historical controls live
  in the separate `work-intrinsic-return-row-order` and
  `work-intrinsic-return-row-area` archives under
  `concise-ch2-cp2/verification`. They are outside this replay.
* `rax_degree` and `rd_terminal_iff` identify the two indices with the
  maximum number of strict cuts. `shear_parameters` also fixes both
  scales. The equalities are equalities of contact rows.
* `response_iff`, `determinant_faces` and `response_det` give the inverse
  column and both tables, including the blank case. `step_power` compares
  the trial weight to the actual forward determinant at the unit.
* `ricci_tensor` and `tangent_origin` identify the signed trace at the
  origin with the same count. The formal mixed-partial obstruction for
  alternative primitives in Appendix B.2 is a further argument in the
  article.

Run in the v2 workspace with the prepared native project.

```sh
python3 -B papers/compact-dual-and-riemann/verification/check_selection.py
```

The checker uses the neighboring `concise-ch2-cp2-rh` checkout, its
`.build/base` proof archive, pinned Lean 4.29.1 executable, shared
single-process guard and `audit/direct-cycle.patch`. It reuses the
guarded runner in `adjoint-return/check_return.py`. If the 65 patched
selection sources match the prepared `.build/thermal-stage` cache it
uses those modules, otherwise it rebuilds them in the temporary stage.
It compiles the appendix, checks the exact input binder domains against
`polar_select`, replays the proof dependencies in an empty kernel and
tests rejection of a corrupted proof. The general theorem uses the
host logic already present in the selection proof. The separate
`selection_rigidity_model` uses the closed model, which also uses
Lean's natural numbers. The two articles use separate verification
environments.

## Classical zero comparison for the radial response

`AdjointReturn.lean` works in the existing classical root development.
The separate native proof in `concise-ch2-cp2-rh/adjoint-return` depends
only on the original incidence datum. It imports none of this code.

For a genuine nontrivial zeta zero s, `zeta_zero_reflected_return`
constructs its arithmetic representatives at s and 1 − s, proves vanishing
at the conjugate of 1 − s, identifies the normalized series, and returns
that series with the reflected adjoint. The number of reproductions
between the two actions can be any natural number, including zero.

`constant_on_zeta_germs_iff_RH` asks that after using the original
adjoint the constant coefficient agree for any two actual zeros with
the same normalized series. The statement proves an equivalence and
does not assume that agreement. `reproduced_series_without_adjoint`
tests the unrestricted calculation at a strip parameter.

Run from the v2 workspace with the parent project's existing pinned
Mathlib build and the shared Lean guard available.

```sh
python3 -B papers/compact-dual-and-riemann/verification/check_classical.py
```

The script rebuilds the paper modules through `TwoSidedClosure`, the
extensions through `ReciprocalPacketGeometry` and the two modules
`ScaleOrbitClosure` and `FractionalPartMellin` in a temporary directory.
The check uses the classical project's axiom audit for every public
theorem. The allowed logical axioms are propext, Classical.choice and
Quot.sound. An extra axiom, a placeholder proof or a warning fails the check.

## Arithmetic weights at the original adjoint

[ArithmeticSections.lean](ArithmeticSections.lean) is an external comparison.
It evaluates the formula for the native weights in the complex numbers.
The complex exponent and continuum subtraction enter here. The native
proof and this calculation run in separate Lean environments.

Write $c=\exp((2\Re s-1)t)$. The theorem `returnedWeight_children`
proves that the returned coefficients $c W_{k,j}(n)$ satisfy both
successor equations and their sum rule. At each positive index $n$,
`returnedWeight_test` determines the input $v$ from which the same
multiplier both advances every parent and recovers the returned base
by acting twice on $v$. The first step forces $u=1/n$. The base then gives
$u^2v=c/n^2$, so $v=c$. By `returnedWeight_unit_iff`, taking $v=1$ at
time one is equivalent to the full adjoint return.

For the classical comparison put

$$
A_N(s)=\sum_{n=1}^N W_{0,0}(n)n^{2-s}-\frac{N^{1-s}-1}{1-s}.
$$

At each nontrivial zero of Mathlib's `riemannZeta`, `axisSection_zero_pair`
gives $A_N(s)\to 1/(1-s)$ and $A_N(1-s)\to 1/s$ by finite Abel summation
and the fractional part integral. Hence both limits give one after
multiplication by their respective denominators. The ordinary adjoint
requires $A_N(s)-\overline{A_N(1-s)}\to 0$ by `axisSection_adjoint_iff`.
Multiplying this difference by $(1-s)\bar s$ gives a limit of
$s+\bar s-1$ by `axisMismatch_limit`. The calculation determines the
difference. Its vanishing at every zero remains to be proved from the
weights for an independent derivation. The replay uses neither
`PublishedReturn` nor an assumed Riemann hypothesis.

## Adjoints at the original zero in Appendix B

The two proof environments share [ZetaAdjointLaw.lean](ZetaAdjointLaw.lean).
Its statement quantifies over every zero of Mathlib's `riemannZeta` except
the negative even integers. It identifies the two labels and proves the
ordinary positive adjoint identity on every scalar coefficient. Even the
exclusion of the pole follows from Mathlib's nonvanishing theorem.

The local check uses Lean 4.29.1 and Mathlib revision
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. From the v2 workspace, run
`shasum -a 256 -c papers/compact-dual-and-riemann/verification/classical-sources.sha256`
to compare the paper modules, checker, additional sources cited in the appendix
and local project pins. The manifest includes files consulted only for the
exposition. It does not certify a proof or include the external archive.

The local replay above now includes `ArithmeticRootClosure`,
`ReciprocalPacketGeometry`, `ZetaAdjointLaw` and
[ZeroAdjoint.lean](ZeroAdjoint.lean). Theorems to inspect are

* `zetaAdjointLaw_iff` relates the common statement to Mathlib's
  `RiemannHypothesis` in both directions.
* `everyZeroReturns_iff_law` passes from that statement to the whole
  power series with the original adjoint for all times and all numbers
  of reproductions. Its converse uses the normalized response at time 1.
* `arithmetic_readout_return_iff_law` checks the actual arithmetic root
  vectors via `arithmeticRH_twoSided_return`. That existing implication
  takes an arithmetic proof as its argument.
* `return_iff_fixed_jet` distinguishes the two reflected labels.
  `reciprocal_packet_adjoint_return` uses the indefinite Hermitian form
  without any assumption on the parameter.

The arithmetic result was already cited at Hilbert–Pólya revision
`26b5257b80104700619aa46374f8c241e7b03670` in the
[Hilbert–Pólya notes](../../../research/hilbert-polya/notes/arithmetic-closure-from-dirichlet-grh.txt).
The [original proof entry point](https://github.com/leanprover-community/riemann-hypothesis/blob/original/src/Main.lean)
supplies `riemannHypothesis`. See the [independent verification](https://math.mit.edu/~drew/grh/)
for the archive, statement comparison and proof checks. This closes the
arithmetic step by citation. The ordinary same-label return is a corollary
of that theorem. The formal reproduction identities alone hold on a larger
set of parameters.

[PublishedReturn.lean](PublishedReturn.lean) contains the application
`zetaAdjointLaw_iff.mpr _root_.riemannHypothesis` for the arithmetic
release. The local Lean 4.29.1 run excludes this file. The independent
verification covers the original release only. For a separate check of
the application, use a prepared build of the original Lean 4.33.1 proof
with its actual `Main` module available. Start in this verification
directory and let `RH_RELEASE` point to that checkout.

```sh
proofs="$PWD"
stage="$(mktemp -d)"
cd "$RH_RELEASE"
lake env lean -R "$proofs" -o "$stage/ZetaAdjointLaw.olean" "$proofs/ZetaAdjointLaw.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -R "$2" "$2/PublishedReturn.lean"' sh "$stage" "$proofs"
```

The final axiom report must contain only the three standard axioms listed
above. The `Challenge` module contains statement placeholders and must
never replace `Main`. Compiled files are specific to the Lean version.
The mathematical substitution in Theorem B.1 is written out in the
article and uses no claim about a shared binary build.
