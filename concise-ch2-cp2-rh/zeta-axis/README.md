# The Riemann series from the compact diagonal

The shortest route we found to the ordinary Dirichlet coefficients starts with the unit and the compact diagonal. It needs no information about primes or trace zeros. See the [external identification and zero criterion](IDENTIFICATION.md) for the evaluation of the series, its continuation into the strip and a test that distinguishes it from the finite traces.

$$
K(x_n,x_n)=(1+n^2)^3,\qquad
\sum_{n=1}^M\left(\sqrt[3]{K(x_n,x_n)}-1\right)^{-s/2}
=\sum_{n=1}^M n^{-s}.
$$

## What Lean proves

Start at the origin. Add the recovered unit and read the compact diagonal at each new row. The zeroth row makes no contribution.

| Result | Statement |
|---|---|
| [zeta_index](RHZetaIndex.lean) | Each natural number labels exactly one comparison row. Different indices give different rows. |
| [zeta_axis](RHZetaArithmetic.lean) | For any quarter turn, the positive Gaussian elements give exactly the rows indexed by positive integers. |
| [zeta_square](RHZetaArithmetic.lean) | Every name of the norm of the row indexed by $n$ has index $n^2$, and conversely. |
| [zeta_diagonal](RHZetaDiagonal.lean) | The compact output index is $(1+n^2)^3$ in the same unit. |
| [zeta_section](RHZetaDiagonal.lean) | At each finite endpoint, the successive observations give precisely the ordered evaluation of the corresponding list of indices. This holds for every test of the index, initial value and binary operation. |
| [zeta_face](RHZetaReadings.lean) | Either normalized face recovers the same tables and supplies the finite comparison. |
| [zeta_return and zeta_model](RHZetaReturn.lean) | The usual local input yields the result at every unit. There also exists a solution without any outer parameter in which it is proved and recorded. |

There are three new definitions. `CountAt` compares ordinary indices with intrinsic successor steps. `AxisSection` describes a finite sequence of diagonal evaluations by its initial value and step. `AxisReadings` collects the conclusions. None appears in the return input. The route checker verifies that `AxisSection` itself has no dependency on `Nat` or `CountAt`.

The general theorem starts from the [formal local return condition](../polarization/README.md). This comprises a positive entry and the two return equalities. The proof uses the scalar and geometric consequences of that input. The [concrete example](RHZetaReturn.lean) builds the selected tables directly from the constructed field and then runs the general theorem. Both proofs work without identifying distinct labels for the same row. Neither identifies the constructed field with the usual complex numbers.

For complex observation values, specialize the result externally with addition and the positive-length Mellin weight. The [analytic argument](IDENTIFICATION.md) gives the Riemann zeta function with its usual normalization. Complex exponentiation, the infinite sum, the error estimate and analytic continuation are outside the Lean proof. RH remains open.

## Verification

The [combined replay](../verification/zeta-axis/replay.txt) extends the [preceding inventory](../trace-powers/README.md). It checks 17,368 declarations and 95 generated recursors in an empty Lean kernel. All 16 local theorems and three definitions report empty axiom lists. The driver rejects a corrupted proof and a changed readback type. It records and reads back all 13,890 theorem statements, with each original hypothesis intact. This establishes no dependence on external axiom declarations in the replay. Lean's own kernel rules remain part of the foundation.

See the [local statements](../verification/zeta-axis/hypotheses.tsv), [complete statement inventory](../verification/zeta-axis/theorems.tsv.gz), [routes](../verification/zeta-axis/routes.tsv) and [scope counts](../verification/zeta-axis/scope.tsv). The general theorem uses 2,750 theorems, the closed example 3,390. The replay also checks earlier branches which neither proof uses.

From the RH package root run

```sh
python3 -B zeta-axis/replay_axis.py --inventory
python3 -B zeta-axis/routes_axis.py --inventory
python3 -B zeta-axis/test_axis.py
```

The first two commands check saved evidence and source hashes. The tests use exact rational arithmetic for finite examples. For a fresh replay, prepare the [base](../polarization/README.md) and run `python3 -B zeta-axis/replay_axis.py`. It uses a single guarded Lean worker with a 9,536 MiB ceiling. The saved run reused successful, hash-matched module compilations and reran the kernel driver in full.
