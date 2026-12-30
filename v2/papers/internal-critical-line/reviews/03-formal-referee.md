# Referee report on *A Sharp Critical-Line Theorem for Finite Prime Traces*

**Recommendation — minor revision for a mathematics journal.** The finite spectral theorems stand on their mathematical proofs. I found no flaw in the main estimates, the midpoint equivalence or the field qualifications that would require changing their statements. The appendix needs two corrections in attribution and a usable account of the initial build. I would withhold a claim of independently reproducible formal verification until a clean build has been demonstrated.

I read the full round 3 source, lines 1–1378, including the appendix and bibliography. All manuscript line numbers below refer to that copy. I checked the cited parts of *Hermitian Geometry from Incidence*, examined the Lean statements and proof routes, compared the Git snapshots with the saved records, and ran the seven Python inventory checks without starting Lean. I did not replay the kernel, reprove the companion manuscript in full, check the external literature for priority or assess any analytic zeta correspondence.

## Changes requested before publication

### 1. Distinguish the exact-root tests in the formal appendix

Lines 1051–1066 and 1288–1291 attribute all three tests of the corollary to `window_model`. The second item prescribes a dyadic number of repetitions of one of two specified primes. The displayed equivalences in `trace-window/RHWindowReturn.lean`, lines 59–78, use `TraceApproach`, `TraceDecay`, the two-band predicate and the existence of some prime band. In `RHTraceLimit.lean`, lines 37–45, `TraceApproach` asks for an exact zero of a path at a nearby parameter. Neither its endpoint nor its order is prescribed.

There is a good formal explanation of the stronger statement. `WindowConclusions` in `trace-window/RHWindowSolution.lean`, lines 43–57, supplies finite dyadic approximation at a power of one of the two primes. `PowerApproximation` in `trace-powers/RHPowersNet.lean`, lines 21–29, constrains the endpoint to `p^k` and gives \(2kN(s-r)\le 1\). This is precisely \(kN(w-w')\le 2\). The proof of `window_model` uses `approach_witness` and `approach_every`, which use cofinality of the counts and the construction in `trace-powers/RHPowersCounts.lean`, lines 19–42. The proof forgets the endpoint when it passes to `TraceApproach`. Interpreting all traces at \(p^k\) as the repeated norm list uses unique factorization up to units. The paper also gives a direct dyadic construction.

I suggest this replacement for lines 1289–1291.

> In every solution, `window_return` supplies finite dyadic approximants at prime-power endpoints in the first two bands. In one constructed solution, `window_model` identifies the geometric condition with approach by arbitrary exact trace zeros and with measured decay. The restriction to repetitions of the two named primes follows from the finite approximation and cofinality of the powers.

### 2. Make the two column conventions and the exceptional case explicit

The distinction between a represented order and existential quantification over orders at an endpoint in lines 1274–1277 is essential and correct. The traces 430 and 421 at lines 363–364 both check, with determinant 100 in each case. It would help to show why the unusual Lean diagonal deserves to be called the same trace.

* In `prime-selection/RHProbeWalk.lean`, lines 25–37, the initial columns are \((1,0)^t,(0,1)^t\). In `RHColumns.lean`, lines 19–33, they are \((1,1)^t,(0,1)^t\). If the paper's matrix is \(\bigl(\begin{smallmatrix}u&v\\h_0&g\end{smallmatrix}\bigr)\), the latter columns are \((u+v,h_0+g)^t,(v,g)^t\) after transfer. The latter diagonal is \((u+v)+g-v=u+g\). This explains `probe_trace_iff` at lines 115–131 of the former file.
* `joined_mode_iff` in `incidence-line/RHWeakDouble.lean`, lines 81–88, assumes a weak string, columns and their representation of the same boundary form. `RHWeakColumns.lean`, lines 26 and 65, supplies the translations. `incidence_trace_return` in `RHIncidenceReturn.lean`, lines 67–87, then compares the two existential tests at fixed endpoint. The paper proves the matrix statement for all nonzero labels and all shifts. The cited formal result uses the internal prime paths and \(z=d^2\).
* At lines 1281–1284, `gap_return` gives a disjunction. Its first branch states \(\tau=2\) and \(N(\tau)=(1+\Delta)\tau\), hence \(\Delta=1\). Its second branch gives the claimed nonnegative remainder. See `trace-gap/RHGapReturn.lean`, lines 33–42 and 51–59. Cite `RHGapEstimate.lean`, lines 22–35, for the stronger initial-column description and observe that a nonempty prime list has \(\Delta\ge 2\). This removes the exceptional branch. The paper's extension to arbitrary \(n_j\ge1\) and the equality classification on lines 655–674 are separate mathematical results.

### 3. Repair the clean-replay instructions

Lines 1310–1333 accurately describe a **saved** incidence run. A reader starting from either cited snapshot encounters a concrete problem preparing the base. `polarization/README.md`, lines 103–107, points to `directional/README.md`, lines 68–73, which starts with `python3 -B audit/check_axisread.py`. Its source check calls `audit/check_register.py`, lines 33–40, which requires exact equality of the historical module list and all top-level Lean files. The inventory has 837 names. Both cited Git trees have 839, the two extras being `ExactReturn.lean` and `RHExactLine.lean`. Calling the Python module-list check alone reproduced “missing or overlapping Lean module”. This occurs before a new kernel audit.

Provide a tested bootstrap script or an archived environment for a clean checkout. One candidate is to build the base in a disposable checkout of `c9e1e378f`, whose 837 root modules match that checker, then advance to the selected snapshot while retaining the prepared base. I verified those file sets only. The proposed sequence still needs a clean end-to-end test. If the article relies solely on archived evidence, say so and identify the fresh command as requiring a separately prepared build.

Give a stable repository or archive link, the relevant subdirectory, a versioned copy of the companion manuscript at lines 1351–1353 and the compiler and proof-data requirements. `verify.py`, lines 165–211, loads the signed modular base at `77923b8e59525c5efb65dda1de41e2c162833c87` or its matching `base.zip`. The base checker pins the executable digest, with a default path for Lean 4.29.1, and checks `support/terms.gz` and `support/inputs.tsv`. The historical build also uses `audit/height.gz` and `audit/frame.gz`. The incidence replay checks prepared objects, stages 95 files, and applies `audit/direct-cycle.patch` in a temporary directory before compilation. See `incidence-line/check_incidence.py`, lines 35–72. The patch changes proof steps in two shear files. Include it in the account of what was checked.

The inventory command checks source hashes, the saved ledger and dependency and binder information. It does not re-elaborate the current text of all theorem statements. The 6,713 declarations belong to the incidence audit. The gap, powers, window and three signed-measurement packages have separate ledgers. List their inventory entry points or link to an index. Do not add the ledger counts, since the dependency sets overlap.

### 4. Specify the hypothesis in the comparison at real contact

Lines 1209–1223 need \(y>0\). For real \(\mathcal E=x\), the imaginary part gives \(2xy=2ay\sin k\). Dividing by \(2y\) and using the real part gives \((a\cos k+\sqrt{1+y^2})^2=0\), whence \(x^2=a^2-1-y^2\). At \(y=0,\ k=0,\ x=a+1\) the displayed determinant equation holds while the stated contact formula fails. This is a local qualification of the comparison. The main equality theorem already assumes \(y>0\).

## Incidence geometry and mathematical scope

The two return laws agree with the companion's Definition 2.1, lines 121–222, including the order of the three table operations and the simultaneous witness for every test and every column on the axis. Theorem 6.1, lines 597–610, identifies the quotient by row agreement with the plane. It allows multiple names for each point and any self-contact as first unit. Theorem 7.3, lines 927–957, uses the cycle partner \(-x\) for the inverse reading and records zero in the singular case. All three cited numbers agree with the companion.

Two short clarifications would improve the passage from incidence to the transfer.

* At lines 263–269 and 1250–1255, the English formulation uses ordinary classical sets. `profiles/RHViews.lean`, lines 19–27, uses invariance under every binary predicate respecting the projection moves and the negation of silence on the axis. In classical sets the equivalence class of the source pair supplies the converse to invariance, and negated silence is equivalent to meeting the axis. This explains the correspondence without claiming these formulations are definitionally identical in Lean. `Directions.lean`, lines 7–14, and `polarization/RHPolarSelection.lean`, lines 46–65, confirm the remaining input and its quantifier order.
* At lines 307–346, the decoding by doubling is valid including singular values. The adjoint is forced by the whole-column requirement, as in `RHIncidenceColumns.lean`, lines 26–62 and 89–105. The decision to compare the two slots in the crossed fashion at lines 380–389, and to test a doubled path at the join, specifies the observable. State explicitly that the return laws have not been shown to single out this observable among all choices. At lines 71 and 80, “a comparison formed from Hermitian pairings” is more precise. The crossed form itself is generally sesquilinear and fails Hermitian symmetry for nonreal \(d^2\).

At lines 349–357 the rounding argument concerns quotients in \(\mathbb Q(i)\). Saying so prevents any suggestion of rounding an arbitrary infinite element of the base field to a standard integer. The formal prime-cover supplier that needs no distinct-name assumption is `residual/RHResidualCover.lean`, lines 95–105. The general scalar proof in lines 375–410 extends the plane and common-index presentation of `RHGraphPair.lean`, lines 63–68. Unequal tuple lengths can be padded with zero. The diagonal argument uses only positivity and testing a member against itself.

The passage from free endpoint tests to the scaled update, lines 442–472, has the correct adjoint and order. The midpoint proof, lines 481–517, treats the vanishing upper-right entry before dividing by it. The first-half test forces a real shift, so the determinant contradiction applies over the stated ordered field. The minor calculation and variation identity, lines 553–600, handle \(m=1\) and only assert simplicity for roots present in the field. At lines 1168–1182 the weights agree with the internal relations `HWZero`, `HWSigns` and `HWShare`. These specify \(tS=v\) and \(2r=S\) for each sign, with \(t\) the first trace coefficient. The complex spectral representation is furnished by the article.

I checked the expansion of the current square, its equality conditions, both stability constants and the second-current exclusion at \(\ell=1\). The positive multiplier modulus and the cyclic convention at the first bond justify the divisions. The dyadic estimate is finite over the entire field class. Passing to arbitrary tolerances uses cofinality of the powers of two. The exclusion of competing bands uses local finiteness of integer norms in the Archimedean case. The infinitesimal example works because each list is an ordinary finite list and each positive algebraic value dominates every positive infinitesimal. The paper correctly reserves the spectral counting argument for \(\mathbb C\) and disclaims an identification with analytic zeta zeros.

## Evidence examined

The two full Git identifiers are `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69` and `1ee4bcd5ba2421c1f5e2350186ccb917dc096020`. I matched all 95 incidence source hashes and the patch to the archived manifest and checked the decompressed ledger digests for the following seven packages. Each saved inventory check passed.

| Package | Python entry point from `concise-ch2-cp2-rh` |
|---|---|
| Incidence | `python3 -B incidence-line/check_incidence.py` |
| Gap | `python3 -B trace-gap/replay_gap.py --inventory` |
| Prime powers | `python3 -B trace-powers/replay_powers.py --inventory` |
| Window | `python3 -B trace-window/replay_window.py --inventory` |
| Observed pairs | `python3 -B hp-return/check_return.py --inventory` |
| Coefficient | `python3 -B hp-coefficient/check_coefficient.py --inventory` |
| Weights | `python3 -B hp-weight/check_weight.py --inventory` |

The archived `verification/incidence-line/replay.txt`, lines 53–56 and 78–96, reports empty axiom lists for the three named results, 6,713 declarations, 58 additional generated recursors, rejection of a corrupted proof and 5,305 recorded theorem statements. These are historical kernel results. The successful inventory checks establish consistency of the saved evidence with the checked sources. The main length and stability theorems, the arbitrary-set band result and the complex periodic comparison remain mathematical arguments in this paper.
