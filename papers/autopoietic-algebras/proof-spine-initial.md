# The CH2/CP2 Compact Dual as a Minimal Constructor of Reductive Lie Symmetry

## Purpose of the rewrite

The paper should no longer begin by proposing four axioms intended to isolate the
quaternions.  It should begin with the classified structure of finite-dimensional
Lie symmetry and ask a construction question:

> What is the smallest geometric symmetry datum that contains a nonabelian
> rank-one carrier, an abelian phase, and a nontrivial interaction between two
> root generators, and from which the remaining reductive Lie symmetry data can
> be assembled by explicit operations?

The candidate is the marked compact-dual datum carried by

\[
\mathbb{CH}^2
=
\mathrm{PU}(2,1)/\mathrm U(2),
\qquad
\mathbb{CP}^2
=
\mathrm{PU}(3)/\mathrm U(2).
\]

The main theorem should initially concern connected compact reductive Lie groups.
It can then be extended to connected real reductive groups by adding compatible
real-form data.  It should not claim to construct arbitrary nonreductive,
disconnected, or infinite-dimensional Lie groups without additional extension
data.

---

## 1. Three levels that must remain distinct

The proof must distinguish:

1. **Lie algebra and root datum.**  This records infinitesimal generators and
   their commutator relations.
2. **Real form.**  This decides which infinitesimal directions are compact,
   split, or paired by conjugation.
3. **Global Lie group.**  This requires an exponential lattice, a covering
   choice, and a central quotient.

The compact-dual geometry participates at all three levels, but it does not make
them identical.

---

## 2. The marked compact-dual constructor datum

### Definition 2.1 (the constructor datum)

Let

\[
\mathcal B_{\mathrm{CD}}
=
\bigl(
\mathfrak{sl}(3,\mathbb C),
\mathfrak{su}(3),
\mathfrak{su}(2,1),
\mathfrak u(2),
\mathbb C^3,
\mathbb C^2
\bigr).
\]

The entries mean:

- \(\mathfrak{sl}(3,\mathbb C)\): the common complexified algebra, of type
  \(A_2\);
- \(\mathfrak{su}(3)\): its compact real form appearing in the CP2 reading;
- \(\mathfrak{su}(2,1)\): its Hermitian noncompact real form appearing in the
  CH2 reading;
- \(\mathfrak u(2)=\mathfrak{su}(2)\oplus\mathfrak u(1)\): the shared marked
  stabilizer;
- \(\mathbb C^3\): the homogeneous projective carrier;
- \(\mathbb C^2\): the tangent carrier after selecting a projective line.

### Proposition 2.2 (geometric identification)

The CH2/CP2 compact-dual object realizes \(\mathcal B_{\mathrm{CD}}\).

### Proof spine

1. Write
   \[
   \mathbb{CH}^2
   =\mathrm{PU}(2,1)/\mathrm U(2),
   \qquad
   \mathbb{CP}^2
   =\mathrm{PU}(3)/\mathrm U(2).
   \]
2. Pass to Lie algebras:
   \[
   \mathfrak{su}(2,1)=\mathfrak u(2)\oplus\mathfrak p_-,
   \qquad
   \mathfrak{su}(3)=\mathfrak u(2)\oplus\mathfrak p_+.
   \]
3. Inside the common complexification,
   \[
   \mathfrak p_+=i\mathfrak p_-.
   \]
4. Verify
   \[
   \mathfrak{su}(2,1)\otimes_{\mathbb R}\mathbb C
   \cong
   \mathfrak{sl}(3,\mathbb C)
   \cong
   \mathfrak{su}(3)\otimes_{\mathbb R}\mathbb C.
   \]
5. Realize CP2 as complex lines in \(\mathbb C^3\), and CH2 as the negative
   lines for a Hermitian form of signature \((2,1)\).
6. At a selected line \(L\), compute
   \[
   T_{[L]}\cong\operatorname{Hom}(L,\mathbb C^3/L)\cong\mathbb C^2.
   \]

**Status:** classical and closed once the quotient conventions are fixed.

---

## 3. Euler closure as the compact/noncompact primitive

### Lemma 3.1 (rank-one Euler closure)

Let \(H\) generate a normalized one-dimensional split direction.  Then

\[
\exp(tH),\qquad t\in\mathbb R,
\]

has no nonzero period, whereas its compact partner

\[
\exp(tiH)
\]

has an integral period lattice.

In the normalized one-dimensional model,

\[
\mathbb R_{>0}=\{e^t:t\in\mathbb R\},
\qquad
\mathrm U(1)=\{e^{it}:t\in\mathbb R\},
\]

and

\[
\ker(t\mapsto e^{it})=2\pi\mathbb Z.
\]

### Proof spine

1. The real exponential is injective:
   \(e^{t+s}=e^t\) implies \(s=0\).
2. Euler exponentiation satisfies
   \(e^{i(t+2\pi n)}=e^{it}\).
3. Therefore
   \[
   \mathrm U(1)\cong\mathbb R/2\pi\mathbb Z.
   \]
4. For a matrix generator with \(X^2=I\), compute
   \[
   e^{tX}=\cosh(t)I+\sinh(t)X.
   \]
5. Since \((iX)^2=-I\), compute
   \[
   e^{tiX}=\cos(t)I+i\sin(t)X.
   \]

### Interpretation

- \(e=\exp(1)\) records normalized open exponential growth.
- multiplication by \(i\) changes the real form of the generator;
- the \(2\pi\)-lattice produces global compact closure.

Euler's identity is therefore the normalized rank-one certificate of the
line-to-circle closure:

\[
e^{2\pi i}=1.
\]

**Status:** elementary and closed.  The period may be shortened by a projective
central quotient, so the global primitive period must always be computed from
the chosen lattice.

---

## 4. Why A2 is the minimal interacting constructor

### Proposition 4.1 (rank-one insufficiency)

An \(A_1\) root datum contains one \(\mathfrak{sl}_2\) triple but no relation
between distinct simple-root generators.  The disconnected datum
\(A_1\sqcup A_1\) contains two triples, but the two factors commute.

### Theorem 4.2 (minimal connected interaction)

The \(A_2\) datum is the smallest connected root datum containing a nonzero
interaction between two simple-root generators.

### Proof spine

1. Rank zero contains only toral data.
2. Rank one contains no pair of distinct simple roots.
3. The disconnected rank-two datum \(A_1\sqcup A_1\) has Cartan matrix
   \[
   \begin{pmatrix}2&0\\0&2\end{pmatrix}
   \]
   and vanishing cross-commutators.
4. The smallest connected rank-two Cartan matrix is
   \[
   A_2:
   \begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
   \]
5. Its Chevalley generators satisfy
   \[
   [e_1,e_2]=e_{\alpha_1+\alpha_2}\neq0.
   \]
6. Among connected simple rank-two algebras,
   \[
   \dim A_2=8<\dim B_2=10<\dim G_2=14.
   \]

Hence \(A_2\) is minimal both by rank-interaction content and by dimension.

**Status:** closed after specifying that minimality is taken in the category of
finite reduced root data with edge gluing as the interaction operation.

---

## 5. Construction operations

The paper must state the allowed operations before claiming generation.

### O1. Disjoint union

Disjoint union of root diagrams corresponds to direct sum of semisimple Lie
algebras and, up to finite central identifications, direct product of groups.

### O2. A2 edge gluing

Glue marked \(A_2\) blocks along common \(A_1\) vertices.  The gluing is
performed at the level of Cartan matrices and Chevalley--Serre generators, not as
an unrestricted free amalgam of Lie algebras.

### O3. Diagram folding

Take fixed data under a finite automorphism of a simply-laced Dynkin diagram,
retaining orbit-size information to recover root-length ratios and edge
orientation.

### O4. Torus adjunction

Adjoin finite products of the \(\mathfrak u(1)\) seed contained in the marked
stabilizer:

\[
\mathfrak t^r\cong\mathfrak u(1)^r.
\]

### O5. Lattice and center selection

Choose a lattice between the root and weight lattices, then pass to a covering or
finite central quotient.  This changes the global group without changing the
semisimple Lie algebra.

### O6. Compatible real-form decoration

Choose a conjugate-linear involution, equivalently Cartan/Satake data, compatible
with the root relations.  Each Cartan direction is compact, split, or paired with
another direction by conjugation.

---

## 6. Generation of simply-laced semisimple data

### Theorem 6.1 (A2 edge generation)

Every finite simply-laced Dynkin diagram is assembled from \(A_2\) edge blocks
glued along their \(A_1\) vertices.

### Proof spine

1. A finite simply-laced Dynkin diagram has diagonal Cartan entries \(2\).
2. Every edge has rank-two Cartan submatrix
   \[
   \begin{pmatrix}2&-1\\-1&2\end{pmatrix},
   \]
   hence is an \(A_2\) block.
3. Nonadjacent vertices have Cartan entry zero.
4. The collection of vertices and edge submatrices reconstructs the full Cartan
   matrix.
5. The Chevalley--Serre presentation reconstructs the corresponding semisimple
   complex Lie algebra from that matrix.
6. This yields all diagrams of type
   \[
   A_n,\quad D_n,\quad E_6,E_7,E_8.
   \]

**Proof obligation:** write the gluing as a colimit of marked Cartan data or give
an explicit generators-and-relations construction.  A picture of Dynkin edges is
not by itself a Lie-algebra proof.

---

## 7. Generation of non-simply-laced data

### Theorem 7.1 (folding)

Every irreducible finite non-simply-laced root datum is obtained by folding a
simply-laced datum:

\[
\begin{aligned}
B_n&\leftarrow D_{n+1},\\
C_n&\leftarrow A_{2n-1},\\
F_4&\leftarrow E_6,\\
G_2&\leftarrow D_4.
\end{aligned}
\]

### Proof spine

For each line:

1. state the diagram automorphism;
2. list its vertex orbits;
3. sum or average roots over each orbit using one fixed convention;
4. compute the folded Cartan integers;
5. verify the resulting root-length ratio and directed multiple edge.

Since the simply-laced source was assembled from \(A_2\) edges, folding extends
the constructor to

\[
B_n,\quad C_n,\quad F_4,\quad G_2.
\]

**Status:** classical, but the final paper should carry at least one general
classical-family calculation and both exceptional calculations rather than only
quoting the fold table.

---

## 8. Compact reductive constructor theorem

### Theorem 8.1 (compact root-data generation)

Under operations O1--O5, the marked \(A_2\) datum contained in
\(\mathcal B_{\mathrm{CD}}\) generates the root data and global forms of every
connected compact reductive Lie group.

### Proof spine

1. Every compact reductive Lie algebra is
   \[
   \mathfrak t\oplus\mathfrak g_1\oplus\cdots\oplus\mathfrak g_m,
   \]
   with \(\mathfrak t\) abelian and each \(\mathfrak g_j\) compact simple.
2. The \(\mathfrak u(1)\) part of the marked stabilizer generates arbitrary
   compact tori under products.
3. Theorems 6.1 and 7.1 generate every irreducible finite root datum.
4. O1 forms the semisimple direct sum.
5. O5 chooses the root/weight lattice and finite central quotient.
6. Therefore every connected compact reductive global form is obtained.

### Minimality clause

No rank-one seed can generate a connected rank-two Cartan interaction under
O1--O5, because it contains no nonzero off-diagonal Cartan integer.  The marked
\(A_2\) datum is therefore a minimal interacting seed for this constructor
category.

**Main immediate claim:** this is the strongest theorem that should be stated
without invoking real-form classification.

---

## 9. Extension beyond compact groups

### Theorem 9.1 (Euler--Cartan real-form extension)

Let \(\mathfrak g_{\mathbb C}\) be a complex reductive algebra constructed by
Theorem 8.1.  Compatible Cartan/Satake decorations determine its real reductive
forms.  For a real form with Cartan decomposition

\[
\mathfrak g_0=\mathfrak k\oplus\mathfrak p,
\]

the compact dual is

\[
\mathfrak g_c=\mathfrak k\oplus i\mathfrak p.
\]

### Proof spine

1. Choose a conjugate-linear involution of \(\mathfrak g_{\mathbb C}\); its fixed
   algebra is a real form.
2. Choose the corresponding Cartan involution and decompose
   \(\mathfrak g_0=\mathfrak k\oplus\mathfrak p\).
3. Verify
   \[
   [\mathfrak k,\mathfrak k]\subseteq\mathfrak k,
   \quad
   [\mathfrak k,\mathfrak p]\subseteq\mathfrak p,
   \quad
   [\mathfrak p,\mathfrak p]\subseteq\mathfrak k.
   \]
4. Replace \(\mathfrak p\) by \(i\mathfrak p\).  Then
   \[
   [i\mathfrak p,i\mathfrak p]
   =-[\mathfrak p,\mathfrak p],
   \]
   producing the compact-dual curvature sign.
5. Interpret compact Cartan directions through nonzero exponential lattices and
   split directions through zero exponential kernel.
6. Use the Satake diagram to enforce compatibility among the local closure
   assignments.

### A2 test case

The common complex algebra \(\mathfrak{sl}(3,\mathbb C)\) has real forms

\[
\mathfrak{su}(3),
\qquad
\mathfrak{su}(2,1),
\qquad
\mathfrak{sl}(3,\mathbb R).
\]

The CH2/CP2 pair directly realizes the first two.  The split form requires an
additional compatible real-structure choice.  The manuscript must say this
explicitly: the geometric pair supplies the minimal complex constructor and one
noncompact dual reading, not every real form without decoration.

---

## 10. Recovery of global real reductive groups

### Proposition 10.1

After selecting a real reductive Lie algebra, the connected global groups with
that algebra are obtained from its simply connected integration by quotienting by
admissible discrete central subgroups.

### Proof spine

1. Integrate the finite-dimensional Lie algebra to its simply connected group
   \(\widetilde G\).
2. Determine \(Z(\widetilde G)\).
3. Choose a discrete subgroup \(\Gamma\subseteq Z(\widetilde G)\).
4. Form
   \[
   G=\widetilde G/\Gamma.
   \]
5. Track the exponential/cocharacter lattice so that projective quotients such as
   \(\mathrm{PU}(3)=\mathrm{SU}(3)/\mathbb Z_3\) are distinguished from their
   simply connected covers.

### Corollary 10.2

The constructor plus compatible real-form and lattice data describes every
connected real reductive Lie group up to isomorphism.

---

## 11. The nonreductive boundary

Every finite-dimensional real Lie algebra has a Levi decomposition

\[
\mathfrak g=\mathfrak r\rtimes\mathfrak s,
\]

where \(\mathfrak r\) is the solvable radical and \(\mathfrak s\) is semisimple.
The constructor above generates the reductive/semisimple part \(\mathfrak s\),
but it does not determine an arbitrary radical \(\mathfrak r\), its action, or its
extension cocycle.

To extend the theorem to all finite-dimensional connected Lie groups, one must add:

1. abelian extension data;
2. representations of the constructed reductive algebra on each radical layer;
3. compatible Lie-algebra 2-cocycles;
4. integration and global topology of the resulting semidirect extension.

Adding arbitrary extensions would make a universal generation statement true but
would weaken the minimality claim.  The first paper should therefore stop at
connected real reductive groups and state the nonreductive case as a sharply
defined boundary.

---

## 12. Quaternionic local carrier as a corollary

The marked stabilizer gives

\[
\mathfrak u(2)
=
\mathfrak{su}(2)\oplus\mathfrak u(1).
\]

Its derived group is

\[
[\mathrm U(2),\mathrm U(2)]
=
\mathrm{SU}(2)
\cong
\mathrm{Sp}(1).
\]

The tangent carrier is \(\mathbb C^2\).  The standard \(\mathrm{SU}(2)\) action
commutes with the invariant antilinear map

\[
J(z_1,z_2)=(-\overline z_2,\overline z_1),
\qquad
J^2=-1.
\]

Hence the tangent doublet is of quaternionic type:

\[
\mathbb C^2\cong\mathbb H
\]

as a one-dimensional quaternionic carrier.  This is now a derived local
consequence of the minimal constructor, not the output of axioms chosen to select
the quaternions.

---

## 13. Proposed main theorem

> **Minimal Compact-Dual Constructor Theorem.**
> Let \(\mathcal B_{\mathrm{CD}}\) be the marked \(A_2\) symmetry datum realized
> by the CH2/CP2 compact-dual object.  Under finite disjoint union, gluing of
> marked \(A_2\) edge blocks along common \(A_1\) vertices, finite Dynkin-diagram
> folding, torus adjunction, and central lattice selection,
> \(\mathcal B_{\mathrm{CD}}\) generates the root data and global forms of every
> connected compact reductive Lie group.  No rank-one datum generates a
> connected rank-two Cartan interaction under these operations.  After adjoining
> compatible Cartan/Satake real-form decorations, the same constructor describes
> every connected real reductive Lie group.  The shared tangent carrier is
> \(\mathbb C^2\), and its derived stabilizer action is quaternionic
> \(\mathrm{SU}(2)\cong\mathrm{Sp}(1)\).

---

## 14. Proposed manuscript outline

1. **Introduction and exact scope**
   - Replace the autopoietic axioms with the constructor question.
   - State compact reductive theorem first.
   - Separate the real-form extension and nonreductive boundary.

2. **The CH2/CP2 marked A2 datum**
   - Homogeneous quotients.
   - Effective projective groups and simply connected covers.
   - Common complexification and stabilizer.
   - Ambient C3 and tangent C2 carriers.

3. **Euler closure and exponential lattices**
   - Line versus circle.
   - Hyperbolic versus trigonometric exponentials.
   - Compactness as a nonzero period lattice.

4. **Minimality of the A2 interaction block**
   - A1, A1 disjoint union, and A2.
   - Cartan matrix and first nonzero cross-commutator.

5. **A2 gluing and simply-laced root data**
   - Explicit Cartan-matrix construction.
   - Chevalley--Serre reconstruction.
   - ADE cases.

6. **Folding and non-simply-laced root data**
   - B, C, F4, and G2 calculations.

7. **All connected compact reductive groups**
   - Torus factors.
   - Products.
   - Root and weight lattices.
   - Centers and projective quotients.

8. **Euler--Cartan extension to noncompact real forms**
   - Cartan decomposition.
   - Satake compatibility.
   - A2 real-form test case.

9. **Global connected real reductive groups**
   - Simply connected integration.
   - Discrete central quotients.

10. **Quaternionic tangent corollary**
    - U2 to SU2 to Sp1.
    - C2 as a quaternionic line.

11. **Boundary of the theorem**
    - Solvable radicals and extension cocycles.
    - Disconnected and infinite-dimensional groups.

12. **Conclusion**
    - The minimal constructor result.
    - What is proved and what requires additional data.

---

## 15. Claims ledger

| Claim | Status | Required support |
|---|---|---|
| CH2/CP2 realizes the marked A2 datum | Closed | Direct quotient and complexification calculation |
| Euler line/circle closure | Closed | Elementary exponential calculation |
| A2 is the minimal connected rank-two interaction | Closed after defining constructor category | Rank and Cartan-matrix argument |
| Every simply-laced finite root datum is glued from A2 edges | Proof required in paper | Cartan matrix plus Serre presentation |
| Every non-simply-laced finite root datum is a fold | Classical; calculations required | B, C, F4, G2 fold verification |
| All connected compact reductive groups are generated | Classical once preceding steps and lattice data are included | Compact group/root-data classification |
| All connected real reductive groups are described after real-form decoration | Classical but not supplied by CH2/CP2 alone | Cartan/Satake classification plus global integration |
| All finite-dimensional Lie groups are generated | Not claimed | Requires radical actions, cocycles, components, and global topology |
| The tangent C2 carrier is quaternionic | Closed | Explicit invariant antilinear map |

---

## 16. Statements to avoid

- Do not say that the geometric CH2/CP2 pair literally contains every Lie group.
- Do not say that A2 alone constructs all groups without naming the gluing,
  folding, lattice, and real-form operations.
- Do not identify the Lie algebra, its real form, and its global group.
- Do not say that SU(2,1) and SU(3) exhaust the real forms of
  \(\mathfrak{sl}(3,\mathbb C)\); the split form \(\mathfrak{sl}(3,\mathbb R)\)
  must be included.
- Do not extend the main theorem to arbitrary solvable or disconnected groups
  without supplying extension data.
- Do not use the quaternionic conclusion as an axiom.  Derive it from the marked
  U2 tangent carrier.

This spine turns the manuscript from a definition-driven uniqueness argument into
a construction theorem grounded in the classified structure of reductive Lie
symmetry.
