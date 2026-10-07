# Arithmetic window and covariance extension

The existing interval certificate now succeeds at support width **X = 2.1**, extending the previously certified X = 2 window across the new prime-power edge of norm 8. The unchanged arithmetic form is strictly positive at this width, using the inherited analytic bounds for all omitted sine modes. This supplies another finite window for the local compact section construction. It does not identify its continuation with the arithmetic covariance for all times.

The complementary covariance experiment now reaches **t = 13.3**, with every Gaussian prime-ideal power of norm at most 984610 retained. Its sampled Gram matrices remain positive after doubling numerical resolution. These covariance calculations are floating-point evidence, separate from the interval certificate.

## Interval certificate at width 2.1

The original `certify_width_transport.py` was run without changes, using 384 low modes, cross columns through 65536, 40 Gamma terms and 256-bit Arb arithmetic. Its arithmetic packet is complete for 0 < X < log(13); at X = 2.1 the visible norms are 2, 4, 5 and 8. The coefficient for norm 8 is therefore included, rather than extrapolating the former packet.

The calculation verifies all 384 LDL pivots in the two parity blocks. It subtracts a finite Schur margin of 10^-7 and still proves positivity. The first high-mode weight is greater than 1.04982, and the bound on the omitted weighted cross-column remainder is less than 4.304 × 10^-7. The smallest certified pivot exceeds 0.00429936; this pivot is **not** an eigenvalue lower bound. Runtime was 188.6 seconds.

The output is [width-2_1-certificate.json](/Users/socrates/projects/physics/fpl/v2/output/lamzouri-remainder/window-evidence/width-2_1-certificate.json), with the complete pivot intervals in the file. The all-mode interpretation uses the analytic Schur and tail argument of the existing source. It is an interval computation, not a Lean theorem or a proof at unbounded widths.

## Wider window probes

The same weighted Schur calculation was explored in floating point before choosing certificate parameters. Increasing the number of explicit cross columns reduces a rigorously derived tail majorant, though the numerical evaluation below does not enclose roundoff.

| Width X | Low modes | Last cross column | Omitted remainder bound | Computed Schur minimum |
| --- | ---: | ---: | ---: | ---: |
| 2.1 | 384 | 32768 | 3.923 × 10^-6 | -2.351 × 10^-6 |
| 2.1 | 384 | 65536 | 4.304 × 10^-7 | 1.143 × 10^-6 |
| 2.25 | 512 | 131072 | 1.710 × 10^-7 | -4.555 × 10^-9 |
| 2.25 | 512 | 262144 | 1.912 × 10^-8 | 1.474 × 10^-7 |
| 2.5 | 768 | 262144 | 6.673 × 10^-8 | -6.597 × 10^-8 |

A negative entry means that this sufficient estimate failed, not that the arithmetic form has a negative direction. At X = 2.25, reducing to 384 low modes leaves the first high-mode lower bound near 0.064; that weak lower bound produces a Schur minimum near -4.38 even after refining the tail. Thus the choice of the low/high split matters independently of the number of cross columns. The 512-mode calculation is a promising next interval-certificate target and already includes norm 9. It has not been interval certified here.

The calculations are retained in `schur-probes.json`, `schur-refinement.json` and `schur-optimization.json` in this folder.

## Covariance beyond displacement 13

The unchanged faithful-packet formula was evaluated on 1331 points of [0, 13.3], at spacing 0.01. The complete arithmetic list has 38850 prime-ideal-power events through norm 984610. The first run used 131072 FFT samples, 32 product factors and 160 Gamma terms; the refined run used 262144 samples, 40 factors and 200 terms.

The largest change on the sampled covariance grid was 1.222 × 10^-7. In the refined run C(0) is approximately 8.3076050031, C(13.3) is approximately -2.2923285506, and the largest sampled absolute covariance for 13 ≤ t ≤ 13.3 is approximately 3.481596. A negative scalar covariance is compatible with a positive Gram matrix.

| Translates | Spacing | Maximum displacement | Refined smallest eigenvalue | Matrix change under refinement |
| ---: | ---: | ---: | ---: | ---: |
| 27 | 0.5 | 13.0 | 0.0354644 | 2.500 × 10^-7 |
| 54 | 0.25 | 13.25 | 8.461 × 10^-5 | 3.445 × 10^-7 |
| 41 | 0.3325 | 13.3 | 0.00129373 | 4.454 × 10^-7 |

The last column is the computed operator norm of the difference of the two matrices. The 54-vector matrix is ill-conditioned, with condition number about 5.71 × 10^5, but its resolution change is substantially smaller than its smallest eigenvalue. This is a convergence diagnostic, not an error enclosure or a positivity theorem between the sampled points.

Independent evaluations of the Gamma contribution by Fourier quadrature and its separated exponential series agree within roughly 3 × 10^-15 at t = 0.701, 0.8, 1 and 2. The omitted product-factor and Gamma-series bounds are recorded separately; they are analytic inequalities evaluated in floating point. They do not account for every FFT, interpolation or roundoff error.

The [reproduction script](/Users/socrates/projects/physics/fpl/v2/output/lamzouri-remainder/window-evidence/covariance_extension.py) writes [covariance-extension.json](/Users/socrates/projects/physics/fpl/v2/output/lamzouri-remainder/window-evidence/covariance-extension.json). The inherited million-norm guard limits this particular implementation to maximum displacement less than approximately 13.3155 when the radius is 1/4. No guard was weakened.

## What the new certificate can supply

At X = 2.1, the inherited strict-positivity construction can form the positive square root of the arithmetic form and transport its local derivative extensions into the infinite compact section tower. For the faithful packet of radius 1/4, the local covariance matching interval increases from |t| < 1.5 to |t| < 1.6. This consequence uses the existing construction; a new transported orbit was not numerically synthesized here.

These operators are the local derivative extensions A_X,theta. They are not identified with the monograph's denominator-node operator T_K or its resolvent. Accordingly, their truncations cannot serve as approximants R_n to the proposed native resolvent without a further operator identity. Nor do the local certificates choose the boundary phase or prove compatibility as X grows. The next concrete step on this route is to certify X = 2.25 and calculate compatibility of the local constructions on their shared arithmetic core, preserving the same pairing and action.

## Reproduction and provenance

The source files and prior certificate were preserved. [provenance.json](/Users/socrates/projects/physics/fpl/v2/output/lamzouri-remainder/window-evidence/provenance.json) records their SHA256 hashes, Python runtime, exact commands and scope. Python-flint 0.8.0 was installed only under this folder's `runtime` directory because neither available Python runtime contained it. Both NumPy and the source arithmetic routines were already available.

The 22 inherited tests in `test_width_transport` and `test_faithful_packet` passed. Their log is [source-regressions.log](/Users/socrates/projects/physics/fpl/v2/output/lamzouri-remainder/window-evidence/source-regressions.log). No full project build was run, and no arithmetic zero table, fitted spectrum or eigenvalue clipping was used.
