# Does exact reproduction of the full symmetry force completeness?

**No for the whole state. A missing endpoint can leave its full symmetry unchanged.** There is a stronger test for which the answer is yes. Require each reconstruction, considered on its own, to distinguish the same symmetries as the original state. The distinction is visible in one exchange of two points.

[Counterexample](ExactCounterexample.lean#L97) · [Single exchange](OneSwap.lean#L50) · [Classical implication](ClassicalResult.lean#L60) · [Verification](#verification)

## What is being reproduced?

Write \(C(x,y,z)\) for the relationship “comparing x and y gives z.” The concise sources call this table K. Here we reserve \(G\) for **the symmetry of the whole system of relationships**, the role of K in the question. A symmetry is a correspondence D covering the carrier in both directions. Whenever D carries \(x,y,z\) to \(x',y',z'\), respectively,

\[
 C(x,y,z)\ \Longleftrightarrow\ C(x',y',z').
\]

The output moves too. This definition includes ordinary permutations. It allows several representatives when a row has them. Equality of symmetries means that **the same D** passes on both sides, in both directions.

I used two descriptions of the relationships.

1. The named relationships include incidence, the unit, the comparison, operations, both signed comparisons, quadrances, spreads and the domains where these measurements are defined. Lean checks that the symmetries of this inventory are exactly those of the comparison graph. The proof uses the native `CoherentMove` and `coherent_iff` results. See [signed_system](ExactCounterexample.lean#L37).
2. Enlarge the inventory to every structural relation, meaning every predicate of a tuple that is invariant under all of G. Index sets can be infinite. Lean proves that recomputing the symmetries of this entire family gives back exactly G. The comparison graph is one member of the family, which proves the reverse inclusion. This last step is a general identity and supplies no existence theorem for missing points. See [recover_sym and all_iff](AllStructure.lean#L62).

An arbitrary predicate that names a point and keeps it fixed independently of the other labels is a new mark. Treating every singleton that way would rule out every nonidentity permutation. The calculation above carries the references with the tuple.

**Completeness** here means that every allowed rapidly converging construction (a `Script`) has an endpoint on this carrier, in the sense of `Intersects`. Lean also tests the three original geometric implications through `LocalBook.Pressure`. Neither test concerns the completeness of an arbitrary metric space.

## Why a missing point can go undetected

There are three ways of comparing the state with the result of a computation. They give different answers on **one and the same example**.

| Object whose symmetries are computed | Result in the countable example |
| --- | --- |
| The joint reading reconstructed from the original comparisons | Every triple returns exactly. Every symmetry and structural relation returns. |
| The whole system consisting of incidence and unit, all individual reconstructions and their common response | Exactly the original symmetry. This remains true with every structural relation included. |
| The common response alone | Only the triple \((o,o,e)\) remains. Some previously forbidden exchanges now preserve it. |

A symmetry of a system must preserve every relationship in it. If one relationship loses the ability to distinguish two points, another may still distinguish them. The symmetry of the system is the intersection of the symmetries of its relationships. One member of an intersection can grow while the intersection is unchanged.

The Lean proof makes this explicit. The orbit computation `JointRead` returns C point by point. Incidence with its unit already determines the same symmetry. Every permitted reconstruction respects the original symmetries. Adding all the reconstructions therefore leaves the full symmetry unchanged, including when some reconstructions admit extra motions of their own. See [joint_exact](AllStructure.lean#L111) and [system_recovery](ResponseSymmetry.lean#L66).

### The counterexample has actual motion

Take the project's countable complex field model and its two-coordinate plane. In familiar coordinates the table is

\[
 F(x,y)=\big((1+x_1\bar y_1+x_2\bar y_2)^3,0\big),
 \qquad C(x,y,z)\ \Longleftrightarrow\ F(x,y)=z .
\]

Conjugating the coordinates preserves the entire comparison. At \(x=(i-1,0)\), \(e=(1,0)\), the comparison gives \((-i,0)\). Conjugating the inputs gives \((i,0)\) as the new output. Keeping the original output would give a false triple. [Lean checks the change explicitly](MovingReturn.lean#L54).

The same model satisfies whole comparison and the signed partnership. Every point belongs to the radial closure of some stage generated from the origin. The entire carrier is the unique nonempty fixed domain for the update followed by radial closure. That statement uses the comparison-defined radial order. Raw generation by taking outputs alone has other fixed sets.

Every allowed script at every finite cutoff recovers C exactly. Yet [one particular script has no endpoint](ExactCounterexample.lean#L45). The [geometric test](GeometricTests.lean#L44) rules out all three implications together for every phase at the displayed axes. At the natural phase it proves the grid, no rectangle, motions, reflection and projection, and disproves the remaining `PointTests` in the second requirement.

The example is a countable algebraic model with two signed comparison rules. It does not exhibit an incomplete analytic \(\mathbb{CH}^2/\mathbb{CP}^2\), or assert that the full Lie groups of those analytic spaces act on the countable model.

## What the stronger symmetry test tells us

For a script U let \(R_U\) be its reconstruction. Let \(S\) contain the triples common to all those reconstructions. The native definitions of `Left` and `Right` test each proposed image at every finite cutoff. The definition of `Redo` uses these images. This is where the unlimited test enters. No proof here assumes a successful image exists, that any edge survives, that a second and third return agree, or that evolution is unitary. **Identifying S with the successor in the primitive datum would itself be an extra specification.**

The results below assume the existing local return and report conditions. One sufficient set of inputs is the reports, local edge exchanges and orbit equation of the reproduced-motion development. These specify which comparisons and constructions are allowed. They have not been obtained from the bare datum.

### One exchange detects the failure

The [single-exchange theorem](OneSwap.lean#L50) constructs an involution D fixing the origin o and unit e. It exchanges the unit's incident axial partner b with a phase point i. The original table distinguishes them. \(C(e,b,o)\) holds and \(C(e,i,o)\) fails.

For this same D, Lean proves without additional axioms

\[
\begin{aligned}
 D\text{ preserves }R_U &\iff U\text{ has no endpoint},\\
 D\text{ preserves }S &\iff \neg\mathrm{Complete},\\
 \text{a true triple of }S\text{ is carried to a false one by }D
    &\iff \mathrm{Complete}.
\end{aligned}
\]

The mechanism is simple. Without an endpoint the response retains just the central comparison. D fixes its labels, so it becomes a symmetry. With an endpoint the response recovers the full table, which still detects the exchange. In the whole system the original incidence keeps detecting the exchange in either case.

### What follows from equality alone?

* **Constructively**, equality of the full classes of invariant relations of C and S is equivalent to \(\neg\neg\mathrm{Complete}\). This rules out any example of a missing endpoint under that equality. This proof alone gives no general method of extracting the endpoints. A witnessed mismatch for the exchange above supplies the positive result. [Constructive comparison](ResponseSymmetry.lean#L75)
* **In ordinary classical logic**, even requiring that S acquire no new symmetry is equivalent to completeness. Comparing each individual reconstruction to C has the same consequence. With the local hypotheses, the symmetry condition also implies the three geometric requirements. Classical choice supplies the function that decodes realized rows. [Classical proof](ClassicalResult.lean#L31)
* Independently, the existence of a symmetry moving an actual output of S, or of a single output of S that can be reused as an input of S, each implies completeness constructively. These are equivalent tests under the same hypotheses. They are potential extra criteria. The calculation leaves their derivation from the bare datum open. [Output tests](LiveDomain.lean#L103)

## Consequence for selection

The calculation separates the symmetry of a state from the ability of each procedure to reconstruct that symmetry independently. The first condition is compatible with the countable example. The second excludes it. To use the latter in a derivation from the datum requires an argument that the specified reconstruction must itself carry the whole symmetry, with no other relationships available to distinguish points. Assuming that step would leave the central selection question unanswered.

## Verification

Run `python3 -B verify.py` from this directory. The check uses the compiled `concise-ch2-cp2` checkout with its `work-intrinsic-comparison-range` development and the matching Lean 4.29.1 binary. Set `CONCISE_CH2_CP2` and `CONTACT_LEAN_ROOT` when using other paths. The latter is the directory containing `bin/lean`. The source package omits the external checkout and compiler.

The verifier checks five checkpoint inventories, the compiler hash and 82 local build artifacts from those stages, builds the nine review modules in a temporary directory with warnings as errors, and compares the result to [axioms.txt](axioms.txt). It uses compiled earlier dependencies. This is a separate check from the concise project's detached kernel replay.

Of 55 reports, 50 have no axioms. Only the five in [ClassicalResult.lean](ClassicalResult.lean) use the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. The counterexample, its specific missing endpoint and the single-exchange theorem have empty axiom lists.
