# Temperature bounds and the obstruction to a frozen return

[Temperature.obstruction](TempReturn.lean#L67) starts with the original whole comparison condition on the table \(K\). It obtains marks \(e,f,o\), the exact return, the sharp shell-decay threshold, and a contradiction for any nonempty collection of cold survivors that admits the required diagonal outputs. No energy budget, minimum cost, initial temperature, cooling schedule, completion principle or list of candidate geometries occurs in this theorem.

The distinction between an endpoint and a limit matters. Growth forces the response on successive diagonal outputs toward zero, even if the temperature stays fixed below the ceiling. It does not force the entire state to attain absolute zero. At a cold endpoint an occupied point cannot supply even its next diagonal value within the surviving support.

## A witness already present at the first step

[Three doublings](TempRigid.lean) give \(K(o,o,e)\) and \(K(e,e,8)\). In numerical coordinates \(o=0\) and \(e=1\). The table preserves these entries through every exact reply. The first nontrivial point is enough to test the cold limit.

| Relative response, with the origin set to one | Origin | First output |
| --- | ---: | ---: |
| At the saturation boundary \(T=1/2\) | \(1\) | \(1/8\) |
| At \(T=1/4\) | \(1\) | \(1/64\) |
| At \(T=1/(2n)\), \(n\ge 2\) | \(1\) | \(8^{-n}\) |
| In the cold limit | \(1\) | \(0\) |

These are relative weights. The boundary row needs no normalized probability distribution at saturation. [Weight existence and uniqueness](TempWeights.lean#L52) hold at every natural exponent. Every finite positive temperature in these examples gives a strictly positive weight. The entries of the table are comparisons, and the weights are readings of those comparisons at a temperature.

[Exact carriage](TempReturn.lean#L24) keeps the response relation at the **same parameter**. If a single weight away from the origin must stay numerically equal at two rational temperatures, [fixed_reading](TempReturn.lean#L40) proves that the temperatures coincide. This is a restriction on the meaning of preservation. The same law can be read at a changing temperature. Preserving every numerical weight would preclude cooling.

## How the geometry supplies the scalar test

Let \(n\) be the pairing of \(x\) with itself, \(h=1+n\), and \(D=h^3\) the compact diagonal. The [metric computation](TempSpread.lean#L38) returns the actual compact quadrance \(q\) and spread \(s\) from the origin,

\[
q+s=1,\qquad hs=1,\qquad ns=q,\qquad D s^3=1.
\]

[ball_coordinates](TempBall.lean#L70) constructs a point of the hyperbolic interior by scaling \(x\). Its squared radius is \(q\) and its hyperbolic diagonal is \(D\). [ball_range](TempBall.lean#L156) proves equality of diagonal ranges in both directions. The construction uses only incidence, the two signs and the compact return theorem.

The [project's thermodynamics paper](../../papers/thermodynamics/tex/main.tex#L439) writes the contrast as \(R=-\tfrac32\log(1-q)\). Thus \(e^{2R}=D\). Its [normalized shell expression](../../papers/thermodynamics/tex/main.tex#L609), up to the common constant, reads

\[
J=e^{2R}-e^{4R/3}=h^3-h^2.
\]

In Lean, [Shell](TempShell.lean) computes this polynomial by recovered products and addition. It proves \(J s^3=q\). On every returned point, \(q\ge s\), so \(D\le 2J\) and \(J\le D\). This factor of two is proved from the geometry.

For positive integers \(a,b\), use \(T=b/(2a)\). A relative weight \(w\) at this temperature satisfies \(D^a w^b=1\). [ScaleAt](TempScale.lean#L69) represents \(T\) on the recovered scalar line by the equation \(a(T+T)=b\). [scale](TempScale.lean#L100) proves existence, positivity and uniqueness, and identifies the threshold by comparing \(T+T\) with the recovered unit. The natural indices count repetitions of the incidence operations.

## What singles out one half

[Decays](TempThreshold.lean#L26) asks whether every natural mark \(m\) is eventually beaten on **all** sufficiently late diagonal outputs, starting anywhere. It tests

\[
(mJ)^b<D^a.
\]

This is the power comparison for \(mJw<1\). It makes sense even in a field that lacks a particular rational root. [sharp](TempThreshold.lean#L75) proves that the test holds exactly when \(b<a\), or equivalently \(2T<1\).

* If \(b<a\), growth eventually makes \(D>m^b\). Then \((mJ)^b\le m^b D^b<D^{b+1}\le D^a\).
* If \(a\le b\), mark two fails on every front, since \(D^a\le D^b\le(2J)^b\). [obstructed](TempThreshold.lean#L56) produces actual witnesses.
* [hot and cool](TempActual.lean) prove the corresponding statements for represented weights. At equality the shell-weighted response is exactly \(q\), which is at least half the unit on a returned point.

The test derives a sharp algebraic tail threshold for the paper's shell. It neither inserts a temperature bound in its definition nor assumes every rational root exists. Identifying this shell polynomial with a continuous volume density, proving convergence of the full partition integral, and justifying the physical interpretation of \(T\) remain outside this Lean result.

## Two distinct limits

1. **Move outward at bounded temperature.** [fades](TempFront.lean#L102) proves that for every natural mark \(m\), eventually \(mw<1\) at every point of the iterated diagonal front. The same bound works from every starting point and at every represented rational \(0<T\le 1/2\), including temperatures that vary between steps. Retained points are still in the enlarged state. In particular, the origin's relative weight stays one.
2. **Lower the temperature at a fixed point.** [uniform_cold](TempCooling.lean#L73) proves that for each \(m\), a common sufficiently low rational temperature range makes \(mw<1\) on every possible diagonal output. [Vanishes](TempFreeze.lean#L25) expresses this pointwise limit using marks. The origin survives, but every generated diagonal value vanishes. This conclusion uses no Archimedean bound on arbitrary scalar points.

[extension](TempReturn.lean#L48) couples exact preservation and novelty to those limits. Every nonempty finite history admits a fresh point whose response is positive at each \(1/(2n)\) for \(n\ge2\) and vanishes in the cold limit. [incompatible](TempFreeze.lean#L56) rules out any nonempty collection consisting entirely of cold survivors and closed under the agreed diagonal outputs. The collection need not be finite.

This is an obstruction to representing exact continuation by the limiting support. It does not say that a zero-weight point is deleted from the underlying mathematical carrier. It also leaves open whether a physical history reaches such a limit, how its metric representation changes, and what fixes a physical unit. The [boundary paper](../../../papers/finite-boundary-load-cosmological-rebranching/tex/main.tex#L194) considers additional channels of metric response and continuation beyond a proposed endpoint.

## Actual examples and proof audit

[Euclid.thermal](TempModel.lean#L29) has no field parameter. In the constructed countable complex model, the existing marked bound on scalars proves that the pointwise cold support consists exactly of the origin. The [general apex theorem](TempFreeze.lean#L63) displays where that bound is used. [real_threshold](TempModel.lean#L43) shows that the same shell threshold, expansion and origin-to-unit obstruction hold on the real ground model, where phase matching fails. The calculation alone cannot select the complex phase.

The [inventory](Declarations.md) indexes 82 theorems and 7 definitions in 19 modules. The [audit](temperature-audit.json) records their types, dependency sizes and transitive local dependencies. All axiom lists are empty. The abstract part is checked independently of both field model namespaces, total script return, and the contact convergence criterion. The proof checker rejects the accounting packages, the [37 excluded historical modules](forbidden.txt) including the four-family search, Mathlib dependencies, axioms, unsafe declarations, partial declarations and quotient primitives. Some earlier files occur on the import path without contributing any term to these proofs.

The detached Lean kernel starts with no imports at trust level zero. It checks 4,674 declarations including 3,268 theorems. Each theorem is recorded by a separately checked proof term on the earlier constructed table, on the countable complex table and universally under whole comparison. Recording an implication retains its premises. Lean's kernel and type theory remain trusted.

Run `python3 -B replay.py` for the detached verification and negative control. It uses the [checker](CheckTemperature.lean), [terms](Temperature.proof.gz), [hashes](pins.json) and the matching Lean 4.29.1 binary. Set `CONTACT_LEAN_ROOT` to the toolchain directory if needed. The negative control substitutes an ill-typed proof for the obstruction in memory and requires rejection of that exact declaration.

Run `python3 -B check.py` inside the project to check the predecessor hashes, rebuild the 19 modules against the local [return development](../work-intrinsic-return-energy/README.md), verify import paths and axiom reports, reconstruct the archive, compare it with the saved proof data and run detached verification. The imported predecessors are read-only. No previous source package is rewritten.
