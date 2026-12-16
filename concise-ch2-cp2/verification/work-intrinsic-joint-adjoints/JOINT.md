# How the CH² and CP² generators fit together

[Orthogonality](fold/JointOrthogonal.lean#L115) · [Both witnesses](fold/JointOrthogonal.lean#L253) · [Table criterion](JointSelection.lean#L48) · [Original inputs](INPUTS.md) · [Proof index](BASIS.md)

## Which operator belongs to which side?

Compare the two generators against **the same positive form**. The hyperbolic generator is self-adjoint and the compact generator is skew-adjoint. Changing to the indefinite form reverses both readings.

On the coordinates recovered from a returned table, put
\[
 h(x,y)=x_1y_1^\dagger+x_2y_2^\dagger,\qquad
 H_\pm((s,x),(t,y))=st^\dagger\pm h(x,y).
\]
The [definitions on scalar codes](OrderedBase.lean#L31) and [four adjoint identities](PositiveForms.lean#L29) give this table.

| Generator | Positive \(H_+\) | Indefinite \(H_-\) |
|---|---|---|
| CH² boost \(B_v(s,x)=(h(x,v),sv)\) | self-adjoint | skew-adjoint |
| CP² rotation \(C_w(s,x)=(-h(x,w),sw)\) | skew-adjoint | self-adjoint |

Thus each generator is skew-adjoint for its own geometry's form. These are algebraic operators on homogeneous coordinates. The proof does not construct analytic exponential flows.

**Why these particular operators?** Start with any total relation on triples. [Test the two adjoint identities](JointBasics.lean#L50) for every input against the three coordinate columns. [Classification](JointRelation.lean#L79) forces the generator on every input. Its direction is exactly the spatial image of the base column. [Linearity](JointLinear.lean#L90), agreement on equivalent representatives and all remaining column comparisons follow. Uniqueness here means agreement on the represented scalar labels. We assume neither linearity nor the off-diagonal block form. The three-coordinate space itself comes from the existing marked geometry.

## Where the complex structure enters

Fix *any* nonzero \(v\), without normalizing its length. Write \(q=(s,v)\), with arbitrary \(s\), and let \(\pi\) read just the two spatial coordinates.

[The square test](fold/JointOrthogonal.lean#L75) says exactly
\[
 \pi C_w^2 q=-\pi B_v^2 q
 \quad\Longleftrightarrow\quad
 w=av\ \text{for some }a\text{ with }aa^\dagger=1.
\]
Indeed, the vector equation reduces to \(h(v,w)w=h(v,v)v\). Anisotropy makes the right side nonzero. Dividing forces the common scalar line, then cancellation gives the unit norm.

Orthogonality is measured by the **symmetric part** of \(h\). Over ordinary complex numbers this amounts to \(\operatorname{Re} h(v,w)=0\). [Together the two readings give](fold/JointOrthogonal.lean#L115)
\[
 \boxed{\quad h(w,v)=-h(v,w)\quad\land\quad \pi C_w^2q=-\pi B_v^2q
 \quad\Longleftrightarrow\quad \exists i\ (w=iv\ \land\ i^\dagger=-i\ \land\ i^2=-1).\quad}
\]
Indeed, the first equality on the common line gives \(i=-i^\dagger\), and the norm identity gives the square. Requiring \(h(v,w)=0\) would [make the square impossible](fold/JointOrthogonal.lean#L165). [Two examples on every returned table](fold/JointOrthogonal.lean#L185) show the distinction. With \(v=(1,0)\), choosing \(w=v\) passes only the square test. Choosing \(w=(0,1)\) passes only the symmetric orthogonality test.

[Fixing both directions](fold/JointOrthogonal.lean#L140) determines the phase uniquely. With a free second direction, [the two orientations](OrderedPhase.lean#L61) are \(i\) and \(-i\). A [single product test on arbitrary relations](JointTrace.lean#L44) reads commuting mixed products and opposite squares at the spatial image of the base. These tests recover the same phase. [The resulting identity](JointPair.lean#L43) holds for every ordered product, with \(J=iI\) skew-adjoint for both forms.
\[
 C_{iv}=JB_v,\qquad
 C_{iv_1}\cdots C_{iv_n}=J^n B_{v_1}\cdots B_{v_n}.
\]

The [equivalent condition on the original labels](fold/JointOrthogonal.lean#L216) is a [four-step symmetry](OrderedCycle.lean#L35) fixing a nonorigin point, with different incidence rows at opposite steps. One successful direction forces this cycle. The cycle then supplies a partner for every live direction. [The real example](fold/JointOrthogonal.lean#L253) has both nonzero generators, continuing history and a unique radial fixed state. No returning marks allow the joint test. [A second closed example](fold/JointOrthogonal.lean#L278) has one phase working for all directions. These witnesses use the project's constructed fields. Neither theorem identifies a complete scalar continuum.

## What fixes the cubic?

[Identical transports and linked histories](JointDegreeTransfer.lean#L41) are possible for every generated positive power. The exact diagonal labels supply more information. The [threshold theorem](JointThreshold.lean#L105) characterizes `ReturnsAt` by four simultaneous conditions.

1. `DiagonalClosed` gives recognized diagonal expansion on the incidence read from the table.
2. The single cell \(K(e,e)\) is single-valued.
3. The [upper bound](JointThreshold.lean#L47) compares the weighted shell at that cell to its measured origin-to-unit quadrance.
4. Decay fails at the ceiling \(T=1/2\) in the project's convention \(T=b/(2a)\).

Write \(d=h^2+g\) for a diagonal label, with \(h\) the compact diagonal form and \(g\) the shell. At the unit \(h=2\). The geometry [gives quadrance and spread \(1/2\)](JointDegreeShare.lean#L28). The bound requires a norm weight \(w\) satisfying \(dw=1\) and \(gw\le 1/2\), in the order defined by norm differences. This gives \(d\le 8\). [Induction through the generated powers](JointCap.lean#L46) leaves \(2,4,8\). No classification of the four geometric families enters.

At the ceiling, decay means that for every generated mark \(m\), sufficiently late frontiers satisfy \(mg<d\). The [linear shell](JointFirstDecay.lean#L63) is nonpositive and the [quadratic shell](JointZeroShell.lean#L74) vanishes. Both branches decay. Nondecay therefore forces \(8\), with exact cubic reconstruction on the table. A [second equivalence](JointThreshold.lean#L120) drops the single-cell condition by testing nondecay on every recognized subtable preserving incidence. Another [criterion using an opposite shift](JointDegreeThermal.lean#L52) has [linear and quadratic counterexamples](JointDegreeModels.lean#L32) to its separate tests.

## Reproduction and growth

The [six simultaneous tests](JointSelection.lean#L48) characterize return together with `script_sign_history`. The last two tests use a single positive mixture at four specified cells and, at every point, a norm response \(d^{2n+1}w^{2m}=1\) with \(0<2m<2n+1\). The latter [constructs a square root](JointClosureHeat.lean#L34) by \((d^{n+1}w^m)^2=d\). A [closed example](JointEntry.lean#L81) satisfies all six tests even though the stronger `Repeat.Law` fails there.

On a returned table the history is equivalent to [the geometric pair and responses approaching the ceiling](fold/JointOrthogonal.lean#L236) at indices \(b=2^{k+1}, a=b+1\) for arbitrarily large \(k\). Every finite nonempty history of linked pairs admits a fresh pair whose repetition realizes an old pair. [Fresh diagonal witnesses](JointClosureFresh.lean#L46) for nonorigin points can avoid every row in a given finite sample, with all old comparisons preserved by every full reply. These are algebraic growth and temperature statements. They do not give a physical length scale or a cosmological evolution.

The [counterexample](JointClosureGap.lean#L34) satisfies ordinary growth, radial uniqueness, positive reproduction, the cycle and the sharp decay threshold simultaneously. It lacks the even response at the unit. The stronger [closed-table route](JointClosure.lean#L58) gives the compact companion and history, but `Flow.ClosedTable` already incorporates detailed geometric and script conditions. Its existence from bare nonemptiness remains open. Likewise, [representation up to a reciprocal](JointSelection.lean#L90) in every nonempty radial fixed state leaves a [separate search question](JointHullFixed.lean#L91) about actual generation of reciprocals.

## Recording the original claims

[Start](INPUTS.md) reaches 19 definitions and structures. [Component recovery](fold/JointFold.lean#L69) proves that return is equivalent to recording its twelve claims separately together with exact table reconstruction. Each step wraps a proposition in `Range.Early K (VerifiedBit K P)`. [Reading](fold/JointFold.lean#L48) requires no return premise. [Writing](fold/JointFold.lean#L57) uses a returned table and a proof of the proposition. The recording rules [can themselves be recorded](fold/JointFold.lean#L110), as can the [six tests](fold/JointFold.lean#L118). [One table](fold/JointFold.lean#L139) witnesses this for every finite depth.

The reading relation includes \(P\leftrightarrow\mathrm{AtUnit}(K,x)\). A recording therefore already carries evidence for the proposition. Finite iteration supplies no independent proof of an arbitrary input and does not derive the inference rules of Lean. The eight new primary definitions are `joint_positive`, `joint_negative`, `joint_read`, `joint_tests`, `joint_generator`, `joint_sum`, `joint_trace` and `joint_bound`. The supplement adds `fold_record`. No new primitive axiom is declared.

## What Lean checked

| Scope | Local Lean files | Named theorems | All proofs reached, including dependencies |
|---|---:|---:|---:|
| [Primary](joint-propositions.md) | 404 | 1,421 | 11,779 |
| [Supplement](SUPPLEMENT.md) | 2 | 18 | 10,433 |
| Distinct across both | 406 | 1,439 | 11,797 |

This extends the separate script-sign copy by **116 named theorems**. The primary replay also includes five generated proofs, 95 explicit definitions and 17 generated match definitions. The new primary block contains 95 general proofs and three model examples. The supplement contains 15 general proofs and three model examples. A separate dependency check excludes `Concise.FieldModel` and `Concise.ClaudeModel` from all 110 new general proofs.

The [primary](joint-audit.json) and [supplementary](fold/audit.json) replays start from empty environments with zero imports and trust level zero. Both reject an intentionally corrupted proof. They check all reachable terms, excluding axioms, unsafe and partial declarations and quotient primitives. The kernel regenerates recursors. All printed axiom lists are empty. The [elaborator import inventory](joint-imports.json) counts 4,844 loaded modules with no Mathlib. The Lean kernel, type theory and computation rules remain the verifying framework.

For every reached theorem, the runner also constructs and checks recording terms on the constructed table, on the countable complex model and universally under `WholeComparison`. A recorded implication still has its hypotheses. The [earlier audit comparison](BASIS.md) finds 2,718 earlier theorems with reported axiom dependencies outside these replays. The archived proofs remain unchanged.

### Recheck

Run from this folder. The first group works from the extracted archive alone and checks the saved evidence. The index includes all reached theorem statements and the 42 earlier reports by reference.

```sh
python3 -B check_package.py
python3 -B joint_inputs.py --query WeakSketch
python3 -B joint_basis.py --query joint_orthogonal
python3 -B joint_basis.py --query joint_complex_witness
```

Fresh proof checking requires the local verification layout, the pinned upstream files and Lean 4.29.1 configured by the sibling `work-intrinsic-script-limits/lean.sh`. The archive omits compiled caches and upstream sibling trees. The replays concatenate the local Lean sources after checking their imports. They use the existing upstream imports to elaborate the proofs before submitting the complete dependency set to the fresh kernel.

```sh
python3 -B run_joint.py
python3 -B fold/replay.py
python3 -B joint_imports.py
python3 -B joint_inputs.py --source
python3 -B joint_closure.py
python3 -B joint_basis.py
```

The logs are [primary](joint-replay.log) and [supplementary](fold/replay.log). See [the entry theorem](JointEntry.lean#L45) for the shared assumptions behind recovery of the operators, table return and preservation of quadrance and spread on both sides.
