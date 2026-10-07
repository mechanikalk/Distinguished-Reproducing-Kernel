# Final theorem spine

## Paper

**The CH2/CP2 Compact-Dual Object: A Minimal Rank-Two Constructor for
Reductive Lie Symmetry**

The authoritative manuscript is `tex/main.tex`. This document records its
dependency structure.

## Exact scope

The main theorem concerns connected compact reductive Lie groups. The extension
to connected Lie groups with reductive real Lie algebra requires two additional
inputs:

1. a conjugate-linear involution selecting the real form; and
2. a closed discrete central subgroup selecting the connected global
   integration.

Arbitrary nonreductive, disconnected, and infinite-dimensional Lie groups are
outside the theorem.

## Geometric seed

The compact-dual object is the marked datum

\[
\mathcal X_{\mathrm{CD}}
=
(\mathbb{CH}^2,\mathbb{CP}^2;K,L_0,
\mathfrak{su}(2,1),\mathfrak{su}(3),\mathfrak{sl}_3(\mathbb C)),
\]

with

\[
K=S(U(2)\times U(1))\cong U(2).
\]

Its two Lie-algebra presentations satisfy

\[
\mathfrak{su}(2,1)=\mathfrak k\oplus\mathfrak p,
\qquad
\mathfrak{su}(3)=\mathfrak k\oplus i\mathfrak p.
\]

The common complexification has type \(A_2\). The derived stabilizer marks an
\(A_1\) subsystem, the stabilizer center supplies one \(\mathfrak u(1)\)
direction, and

\[
T_{L_0}X_\pm
\cong
\operatorname{Hom}(L_0,\mathbb C^3/L_0)
\cong\mathbb C^2.
\]

## Constructor operations

1. Finite direct sum of Cartan data.
2. Rank-two local assembly:
   - each vertex carries \(A_1\);
   - each edge carries \(A_2\);
   - each nonedge carries the commuting \(A_1\sqcup A_1\) relation.
3. Admissible finite diagram folding using orbit averages.
4. Finite products of the central \(U(1)\) seed.
5. Simply connected compact integration and quotient by a finite central
   subgroup, including subgroups that identify torus and semisimple centers.

The assembly graph is input specifying the recipe. The claim is universality of
the local relation block, not generation of the recipe without input.

## Theorem dependencies

### 1. Cartan compact duality

The bracket inclusions for
\(\mathfrak{su}(2,1)=\mathfrak k\oplus\mathfrak p\) imply that
\(\mathfrak k\oplus i\mathfrak p\) is the compact form
\(\mathfrak{su}(3)\). The two symmetric-space curvature signs are opposite.

#### Explicit tangent generation and Euler action

Before using root-system minimality, Section 2.1 now calculates the connection
between the tangent and stabilizer in the signature (2,1) matrix model:

\[
[X(u),X(v)]=H(uv^\dagger-vu^\dagger),\qquad
[H(A),X(u)]=X((A+\operatorname{tr}(A)I)u).
\]

The four real tangent generators produce all four stabilizer generators.
Their real Lie closure is therefore the full eight-dimensional
\(\mathfrak{su}(2,1)\). The central stabilizer element

\[
Z=-\tfrac16([X_1,Y_1]+[X_2,Y_2])
\]

acts on the same tangent by \(QX(u)=X(iu)\), giving \(Q^2=-I\) and
\(\exp(tQ)=\cos(t)I+\sin(t)Q\). This is an explicit construction in the
CH2 candidate; the Euler identity alone does not exclude higher dimensions.

The companion implementation is
[`CH2LieCommutators.lean`](../../v2/Drk/Papers/NoFreeParameters/CH2LieCommutators.lean)
in namespace `Drk.FPL.CH2LieCommutators`:

| Paper statement | Lean declaration |
| --- | --- |
| Three block commutator identities | `tangent_commutator`, `stabilizer_tangent_commutator`, `stabilizer_commutator` |
| Full tangent-generated Lie algebra | `tangentLieSpan_eq_su21` |
| Eight independent real coordinates | `coordinateEquiv`, `su21_real_dimension` |
| Central phase from tangent brackets | `Z_from_tangent_commutators`, `Z_tangent_action` |
| Identification with the existing kernel generator | `ad_Z_eq_geometricGenerator` |
| Identification with the existing geometric flow | `Q_flow_eq_geometricFlow` |
| Quadratic identity and exponential return | `Q_square`, `Q_euler`, `Q_half_return`, `Q_full_return` |

`Q_euler` uses the existing `ConjunctiveReturn.exponential_formula` theorem.
The definitions and proofs are audited by
[`CH2LieCommutatorsChecks.lean`](../../v2/checks/CH2LieCommutatorsChecks.lean),
which is included in the v2 axiom-check script.

### 2. Minimality

Rank one contains no pair of distinct simple roots. The irreducible finite
rank-two systems are

\[
A_2,\qquad B_2=C_2,\qquad G_2,
\]

with respectively \(6,8,12\) roots and Lie-algebra dimensions \(8,10,14\).
Thus \(A_2\) is the unique smallest connected rank-two interaction seed.

### 3. Simply-laced reconstruction

For a finite simply-laced graph, the full Cartan matrix is determined by its
rank-two principal submatrices. The Chevalley--Serre presentation is pairwise
in the simple-root indices, so vertex, edge, and nonedge data reconstruct the
semisimple complex Lie algebra. Positive-definite connected cases are

\[
A_n,\quad D_n,\quad E_6,\quad E_7,\quad E_8.
\]

### 4. Folding

For an admissible automorphism and orbit averages

\[
\beta_O=\frac1{|O|}\sum_{i\in O}\alpha_i,
\]

the folded Cartan integer is

\[
a^\sigma_{OP}
=
\frac{2(\beta_O,\beta_P)}{(\beta_O,\beta_O)}
=-\frac{E(O,P)}{|P|}.
\]

This yields

\[
D_{n+1}/\mathbb Z_2\to B_n,\qquad
A_{2n-1}/\mathbb Z_2\to C_n,\qquad
E_6/\mathbb Z_2\to F_4,\qquad
D_4/\mathbb Z_3\to G_2.
\]

Orbit averages, rather than orbit sums, fix the \(B_n/C_n\) orientation.

### 5. Compact global groups

For connected compact reductive \(G\),

\[
\mathfrak g=\mathfrak z\oplus[\mathfrak g,\mathfrak g],
\]

and there is a finite central quotient

\[
G\cong(T\times G_{\mathrm{sc}})/F.
\]

The preceding steps construct the compact simple factors of
\(G_{\mathrm{sc}}\); products of the marked \(U(1)\) construct \(T\); the final
operation selects \(F\).

### 6. Real-form extension

Every real reductive Lie algebra is the fixed algebra of a conjugate-linear
involution of a complex reductive algebra. Satake data encode the semisimple
real form. For a Cartan decomposition

\[
\mathfrak g_0=\mathfrak k\oplus\mathfrak p,
\]

the compact dual is

\[
\mathfrak g_c=\mathfrak k\oplus i\mathfrak p.
\]

The CH2/CP2 geometry directly gives the pair
\(\mathfrak{su}(2,1)\leftrightarrow\mathfrak{su}(3)\); it does not select
\(\mathfrak{sl}_3(\mathbb R)\) without an additional involution.

### 7. Quaternionic tangent corollary

For

\[
J(z_1,z_2)=(-\overline z_2,\overline z_1),
\]

one has \(J^2=-I\) and \(Jg=gJ\) for \(g\in SU(2)\). Therefore the tangent
doublet is quaternionic under the derived stabilizer. The statement does not
extend to the full central \(U(1)\) action.

## Main theorem

Under the five stated operations, the marked root and torus data of the
CH2/CP2 compact-dual object construct every connected compact reductive Lie
group. No rank-one seed contains a connected rank-two interaction, and \(A_2\)
is minimal among irreducible finite rank-two seeds. Real reductive forms and
their global integrations follow only after adjoining the involution and
central quotient data stated above.
