# A unit phase from one midpoint

[Closed example](ReturnNormEntry.lean#L83) · [Thermal equivalence](ReturnNormThermal.lean#L37) · [Growth](ReturnNormBridge.lean#L67) · [All declarations](norm-inventory.md) · [Binary tests](norm-inputs.md)

## What fixes the phase

For each returning chart write \(a^\dagger\) for the recovered scalar involution and \(N(a)=aa^\dagger\). A represented magnitude means a value \(N(z)\). A unit phase satisfies \(i^\dagger=-i\) and \(i^2=-1\). Scalar expressions below expand into incidence operations in Lean.

Take an **ordered** pair \(x,y\) on the axis with \(xy=1\) and \(K(x,y,o)\), a compact zero. The compact zero and reciprocity force both scalars to be skew. The [midpoint construction](ReturnNormMid.lean#L34) uses only addition and division already reconstructed from the chart. Write
\[
 x=m+d,\qquad y=m-d.
\]
Both \(m\) and \(d\) are skew. Hence \(m^2-d^2=1\) gives the [key identity](ReturnNormGap.lean#L73)
\[
 N(d)=1+N(m).
\]

The return at **one point** \(m\) supplies a represented \(b\) with \(b^2=1+N(m)\). It is nonzero. Consequently \(i=d/b\) is skew and \(N(i)=1\), so \(i^2=-1\). The [equivalence](ReturnNormThermal.lean#L37) proves the converse and uniqueness of both factors \(i,b\) for these ordered inputs. In particular the orientation depends on the ordered data. Across all solutions the two signs remain possible.

The [converse construction](ReturnNormRealize.lean#L37) starts with any orientation and uses any represented \(u\) different from its reciprocal. For example \(u=2\) gives
\[
  x=2i,\quad y=-i/2,\quad m=3i/4,\quad d=5i/4,\quad b=5/4.
\]
The proof [constructs two and its reciprocal](ReturnNormRealize.lean#L73) and requires the observed midpoint to be nonzero in the [existence equivalence](ReturnNormSingle.lean#L56). No hypothesis that the chart has a response everywhere enters this equivalence.

## Reading the return from the table

For a ternary table, write \(K(x,y,z)\) when \(z\) is the output at \((x,y)\). Let \(e\) be the value of a constant row. The [diagonal test](ReturnNormSingle.lean#L37) at \(m\) asks for entries
\[
  K(m,m,a),\qquad K(y,y,t),\qquad K(t,t,u),\qquad K(a,e,u).
\]
Here \(y\) is a fresh witness. This test mentions no temperature or square. On a returning chart it is equivalent to the algebraic thermal response with exponents \(3,2\), or [some odd and smaller positive even exponents](ReturnNormSingle.lean#L50). A response of exponents \(p,q\) at diagonal label \(a\) is a represented \(w\) with \(a^p w^q=1\).

Use [common reversal](ReturnNormReversal.lean#L36) to find the rows on which every reversing correspondence gives the opposite point. These are exactly the skew scalars, including zero. A live row is one whose isolation gives a contradiction. The [new test](ReturnNormLaw.lean#L37) requires a live reversed row and the diagonal test only at live reversed rows.

1. For a live reversed \(x\), take its reciprocal \(y\). The midpoint is itself reversed. Its diagonal test gives the [first phase](ReturnNormReversal.lean#L64). When the midpoint vanishes its response follows directly.
2. Rotating a fixed scalar \(a\) by that phase gives a skew scalar of norm \(a^2\). The restricted test now supplies a [represented root](ReturnNormFixed.lean#L36) \(s\) of \(1+a^2\).
3. For a second fixed scalar \(b\), apply the same result to \(b/s\). The two represented roots multiply to a [represented root of \(1+a^2+b^2\)](ReturnNormPlane.lean#L37). Decompose each axial scalar into its fixed components and apply the existing axis-to-plane result. This [recovers the response everywhere](ReturnNormPlane.lean#L64).

Under marked return, [the restricted test](ReturnNormLaw.lean#L42) yields both ordered product identities and the response on the full plane. It is equivalent to the [finite growth rule](ReturnNormBridge.lean#L67). That rule retains the previous step and stores the comparisons of every pair of outputs on fresh rows, with a new bounding row. Simple strict growth by itself is weaker.

## How the two generators enter

On a shared positive form the hyperbolic boost \(B\) is self-adjoint and the compact rotation \(C\) is skew-adjoint. The signs reverse on the indefinite form. A [single adaptive measurement](ReturnNormProbeMixed.lean#L101) replaces the earlier two fixed measurements. For the two product orders, form the difference of their spatial outputs and pair against that difference. [Anisotropy](ReturnNormProbeChord.lean#L55) makes the result detect equality. This requires access to both outputs to construct the testing direction.

* At \(U=(1,0)\) and \(z=(0,U)\), the mixed test for \(C_uB_U\) detects exactly \(u=(a,0)\) with \(a^\dagger=-a\). The [bridge to reversal](ReturnNormRead.lean#L44) relates the first component to the original table. One radial incident edge through it [forces reciprocity](ReturnNormRead.lean#L64). The [resulting criterion](ReturnNormRead.lean#L79) uses the diagonal test at the nonzero midpoint.
* For a proposed map \(D\) on every direction, compare \(C_{D(v)}B_U z\) with \(B_v C_{D(U)}z\) using the same construction. These readings for all \(v\) force one skew scalar for the entire map. If the induced spatial action retains just **one original incident pair**, the [norm is one](ReturnNormProbeEdge.lean#L45). This combination is [equivalent](ReturnNormProbeProducts.lean#L85) to both identities
  \[
    C_{D(v)} B_w=B_v C_{D(w)},\qquad
    C_{D(v)} C_{D(w)}=-B_v B_w
  \]
  for all inputs. The condition on an arbitrary \(D\) does not assume linearity or ask for a square measurement.

## Two descriptions of the datum

The [binary description](ReturnNormAxisBase.lean#L49) asks for symmetry, a parallel shift, returning axis walks and turns. Each walk tracks one point. The relation includes a choice of generating motions for the walks. Each crossing test needs one surviving incidence edge, which may start anywhere and may depend on the motion. Tests run only against the chosen generators. [Fixing a row with a neighbor](ReturnNormAxisFixed.lean#L39) and [propagation along a walk](ReturnNormAxisLift.lean#L38) recover the anchored checks against all paired motions. The [exact equivalence](ReturnNormAxisDatum.lean#L77) retains the old marked solutions. The input vocabulary still has 14 project definitions, two structures and 14 core logical declarations.

The [table description](ReturnNormLaw.lean#L73) combines whole comparison with the reversal and diagonal test above. Whole comparison constrains which comparisons are recovered by all productive replies. It is a substantive condition. The [bridge theorem](ReturnNormBridge.lean#L42) proves equivalence between the binary description and existence of such a table related by incidence, matching the constant label to a reference with distinct names on its axis. The binary side permits repeated names off that axis.

The [recording theorem](ReturnNormEntry.lean#L37) includes both table tests, the recovered binary criterion, the equivalence, the finite growth rule and the recording rule at every finite depth. Its converse reads only the first two records. The [closed example](ReturnNormEntry.lean#L83) exhibits a nonzero midpoint and its uniquely oriented factorization with no hypotheses.

These conclusions do not prove that bare preservation plus addition of a new relation forces whole comparison or the particular growth rule. They do not establish uniqueness of the unmarked mathematical universe, completeness of the classical complex field or an absolute physical length. Lean's type theory and kernel remain part of the verification.

## Evidence and limits of proof recording

* The [intrinsic inventory](norm-inventory.md) covers 64 theorems and seven definitions across 22 modules. All 71 axiom lists are empty. Only the closed example reaches the constructed field model. The general results use 5,344 declarations including 4,070 proofs.
* The separate [dependency checks](norm-audit.json) reach 102 declarations for the fixed-row arguments and 131 for recovering the full crossings. These proofs precede scalar reconstruction. The derivation of both product laws and the full thermal response from the restricted test reaches 3,374 declarations including 2,502 proofs. It uses marked return and the restricted test without assuming the previous joint selection, the growth law, a field model or the binary return criterion.
* Two runs including a fresh copy produced identical [proof input](norm-input.txt), [kernel log](norm-replay.log) and [report](norm-audit.json). Each empty kernel at trust level zero checked 15,133 submitted declarations including 11,224 proofs plus 250 generated recursors. Each rejected a corrupted proof and checked the recording of the submitted proofs. The intrinsic proof closure has no Mathlib, Drk, quotient primitive, opaque declaration, placeholder, `Classical.choice`, `propext` or `Quot.sound`.
* A [separate historical comparison](legacy/README.md) proves a limit of semantic recording. Renaming an unused bound register in a true formula preserves every record at every assignment and depth, but makes its smallest accepted code arbitrarily large. The [obstruction](legacy/Record.lean#L76) rules out guaranteed bounds from these semantic records alone. It leaves methods that read syntax open. This comparison has five theorems and two definitions with empty axiom lists and **uses historical Drk, Mathlib and Batteries declarations** in a separate replay.
* The [historical inventory](norm-history.json) still counts 4,908 of 7,343 original statements as retained or recovered. The remaining 2,435 include helpers. The new equivalences and obstruction earn no historical credit for a changed statement.

## Verification

Extract the package and run the saved evidence checks from its directory.

```sh
python3 -B check_norm.py
```

For fresh kernel replays on this installation, use the following commands.

```sh
ulimit -s 65520
python3 -B replay_norm.py
python3 -B legacy/replay_legacy.py
```

The [parent archive](ReturnGeo.zip) is pinned by SHA-256. Elaboration needs Lean 4.29.1 from [lean.sh](lean.sh) and compiled parent modules on [the listed paths](lean_path.txt). The historical comparison additionally needs the compiled historical libraries. The archive includes the proof sources and saved evidence. Compiled objects are external.
