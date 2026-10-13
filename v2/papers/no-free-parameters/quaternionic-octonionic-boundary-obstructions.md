# Quaternionic and octonionic boundary obstructions

October 9, 2026. Status: **proved reference geometry and conditional exclusion**.
No new datum requirement, C7 premise, or successful H/O return is assumed.

The original paper's invariant-line route can be tested by contradiction:

\[
\text{hypothetical full realization}
\Longrightarrow \text{nonzero primitive real line with the required symmetry}
\Longrightarrow \bot.
\]

The new Lean modules calculate the second implication using symmetries of
the actual reference boundary brackets, rather than an arbitrary rotation
group on a vector space of the same dimension. The first implication remains
a construction obligation. In particular, one output state does not by itself
prove that its primitive response has real rank one.

## Quaternionic calculation

`QuaternionicBoundaryObstruction.lean` uses mathlib's `Quaternion ℝ` and

\[
V=\mathbb H^m,\quad Z=\operatorname{Im}\mathbb H,\qquad
\beta(x,y)=\operatorname{Im}\sum_j\overline{x_j}y_j.
\]

For a unit quaternion q, the right action x ↦ x q̄ and the vertical
conjugation z ↦ qzq̄ preserve the horizontal real Gram form and satisfy
β(xq̄,yq̄)=qβ(x,y)q̄. Their product preserves the two-step boundary bracket.
The simultaneous conjugation x ↦ qxq̄ also preserves the bracket and Gram
form and fixes every vector with real coordinates.

Lean calculates q=(1+i)/√2 and q=(1+j)/√2 on the imaginary coordinates.
These are quarter-turns in the j,k and k,i planes. No nonzero unoriented real
line is invariant under both. Thus `no_invariant_vertical_line` is proved
using genuine quaternionic actions; it does not rely on a quaternionic
determinant or a commutative scalar trace.

If m>0, every z is a bracket value: use a coordinate with x=1 and y=z.
`secondLayer_eq_top` identifies the bracket-generated layer with all Z. If
m=0, the bracket-generated layer is zero (`secondLayer_zero_horizontal`).
This edge case matters for quaternionic hyperbolic dimension one; the
displayed three-dimensional vertical coordinate factor is then not a
three-dimensional commutator layer.

Source comparison: Cao–Parker, [*Shimizu's lemma for quaternionic hyperbolic
space*, §2](https://www.maths.dur.ac.uk/users/j.r.parker/img/Quat-Shimizu.pdf),
uses the boundary group H^(n−1) × Im H with cocycle
2 Im(ζ₂*ζ₁). With our ordered β, that cocycle is −2β and the group
commutator is −4β. These are stated coordinate conventions for the reference
boundary; no rescaling of the maintained DRK kernel is asserted.

## Octonionic calculation

`OctonionicBoundaryObstruction.lean` defines the Fano-coordinate product on
O=R⊕R⁷, then β(x,y)=Im(x̄y) and the two-step bracket on O⊕Im O.
The chosen multiplication table follows Alesker–Gordon,
[*Octonionic Calabi–Yau Theorem*, §2](https://doi.org/10.1007/s12220-024-01736-0).
It is an explicit coordinate model, not a new associative octonion instance.

The following two real-linear equivalences preserve the full octonion
product, conjugation, Gram form and boundary bracket:

\[
C(v_0,\ldots,v_6)=(v_1,\ldots,v_6,v_0),\qquad
S(v)=(v_0,-v_1,v_2,-v_3,-v_4,-v_5,v_6).
\]

Their horizontal extensions fix the real coordinate. If a nonzero line were
C-invariant, any zero coordinate would force all coordinates to vanish.
S-invariance then forces its eigenvalue to be +1 from coordinate zero and
forces coordinate one to vanish, a contradiction. This proves
`no_invariant_line`; any symmetry family containing these two maps inherits
the obstruction. No unproved claim about arbitrary unit-octonion conjugations
is used.

`beta_one_pure` calculates β(1,z)=z, so every imaginary coordinate occurs as
a bracket value. Real bilinearity, alternation, vanishing nested brackets,
bracket covariance and metric preservation are checked separately.

The connection to the Cayley hyperbolic reference boundary is the nilpotent
root-space bracket in Kollross,
[*Octonions, triality, the exceptional Lie algebra F4, and polar actions on
the Cayley hyperbolic plane*, §4, (4.2)](https://arxiv.org/html/1802.08075v2#S4):
the horizontal and second layers are O and Im O, with vertical term
x ȳ − y x̄. This is 2 Im(x ȳ); our alternative convention is connected by
conjugating both horizontal arguments, explicitly recorded in
`beta_other_convention`. Kollross uses a different Fano basis. No full
F4 manifold/kernel implementation or basis-comparison equivalence is claimed.

## Connecting a hypothetical reproductive realization

`BoundaryLineConnections.specified_rank_one_output_excluded` already gives
the contradiction when the complete generating input is fixed and the
specified output is unique and covariant. The new H/O no-line results can be
substituted directly into that theorem.

There is a less restrictive route: the complete input may move while the
primitive line depends only on preserved boundary data. The new
`BoundaryReadoutDescent.invariant_of_base_descent` proves invariance from that
calculated descent. `NoncomplexBoundarySelection` specializes the resulting
contradiction to the two concrete H/O representations. Neither route requires
constructing a successful return in an excluded family.

The exact outstanding connection is to prove, under a hypothetical full
realization, that its required nonzero primitive readout has rank one and is
identified with a line in this same geometric layer, with the relevant
specification/readout transport. Then either:

1. one required admitted complete input is fixed by the obstruction symmetries;
   or
2. the primitive readout is proved to descend to boundary data preserved by them.

The real-label fixedness calculations support investigation of a real-axis
test packet. They do not yet prove that its actual kernel sections, admission,
volume/fiber data and all retained content form a fixed complete DRK input.
Likewise, covariance alone does not prove descent. The theorem
`exists_same_base_different_readout` records that distinction explicitly.

This result strengthens the geometric supplier. Universal exclusion of the
H/O DRK families, compact-dual compatibility, and full classification coverage
remain open; the frozen manuscripts and abstract datum are unchanged.

Full `DRK_LEAN_CHECK_JOBS=4 make check` passed: 145 check files, 1,654
standard-axiom dependency reports, 6 rebuilt checks and 139 cached checks.
The new modules contain 66 proved theorems and 25 check examples, with 51
new dependency reports. All frozen-source checksums and existing diagnostics
passed. Source hashes remained unchanged during the run. See
[the verification record](../../checks/noncomplex-boundary-verification.json)
and [the full audit log](../../checks/noncomplex-boundary-make-check.log).
