# Spectral bounds from the point equation

[The main theorem](spectral/RHSpectralClosure.lean#L23) starts with the same positive entry and point equation as [the previous selection proof](pointlaw/RHPointLawClosure.lean#L21). At every unit, the two selected graphs carry the finite Gram bounds by membership. [An example exists without hypotheses](spectral/RHSpectralClosure.lean#L52). The general result is independent of that example.

| Finite Gram operator | Rank bound | Spectral conclusion |
| --- | --- | --- |
| Compact | At most three | All eigenvalues are nonnegative |
| Noncompact, in the manuscript convention | At most three | At most two positive and at most one negative direction |

These bounds concern the homogeneous Hermitian pairings used to form the kernels. [The input audit](verification/spectral/criterion.tsv) tracks the ten definitions used to read the original point equation. The new abbreviations [GramEntry, GramRead, GramEigen](spectral/RHSpectralEntry.lean#L24) and [GramMixed](spectral/RHSpectralMixed.lean#L23) describe matrix entries, products, eigenpairs and the operator pairing on the recovered geometry. [GramBounds](spectral/RHSpectralBounds.lean#L23) collects conclusions. None appears in the initial equation.

## Which matrix?

Use the convention that a Hermitian pairing is linear in the first argument. Write a homogeneous vector as $Y=(a,x)$ with scalar $a$ and plane vector $x$. In the recovered coordinates the two pairings are

$$
 G_+(Y,Z)=a\overline b+\langle x,y\rangle,\qquad
 G_-(Y,Z)=-a\overline b+\langle x,y\rangle,\qquad Z=(b,y).
$$

The underlying noncompact Lean form has the opposite overall sign. The new entry relation accounts for this once. Interior unit representatives therefore have diagonal $-1$. Unit representatives on the compact side have diagonal $1$. The inequalities themselves hold without a normalization assumption.

[The link to the two faces](spectral/RHSpectralNamed.lean#L63) puts the scalar coordinate equal to the unit. The compact graph cubes $G_+$. The partner takes the reciprocal of $(-G_-)^3$ using the existing blank convention at a pole.

The rank bound applies **before** the cubic. For example, take the compact unit representatives
$$
(1,0,0),\ (0,1,0),\ (-3/5,4/5,0),\ (-4/5,3/5,0).
$$
Their Gram matrix has rank two. The determinant of its entrywise cube is $9144576/244140625$, so that cube has rank four. This is an [exact rational check](audit/test_spectral_examples.py), separate from the Lean proof.

## Proof

Let $N_{ij}=G(Y_i,Y_j)$ on an enumerated finite set of labels, possibly empty. For a column $u$ form a single homogeneous vector

$$
 A_u=\sum_j \overline{u_j}Y_j.
$$

[The construction](spectral/RHSpectralLift.lean#L34) evaluates against any probe, so it works without choosing a name for every matrix entry. In particular,

$$
 (Nu)_i=G(Y_i,A_u),\qquad \langle Nu,v\rangle=G(A_v,A_u).
$$

Conjugating the coefficients gives the usual row action, with entry $N_{ij}$ in row $i$. [The matrix theorem](spectral/RHSpectralLift.lean#L63) and [the eigenpair comparison](spectral/RHSpectralNamed.lean#L35) check this against the existing indexed operator. The [second identity](spectral/RHSpectralMixed.lean#L50) implies self-adjointness.

1. **Rank.** [One triple](spectral/RHSpectralRank.lean#L41) works for every row of the output. In ordinary matrix terms the image lies in the span of the three fixed coordinate columns. Each row has an output and every name for it gives the same comparison. [Independence of the three coordinates](spectral/RHSpectralCoordinates.lean#L24) holds on the ambient homogeneous space. A particular packet can have smaller rank.
2. **Compact sign.** Taking $u=v$ gives a [nonnegative quadratic form](spectral/RHSpectralDirections.lean#L23). For an eigenpair $Nu=c u$ the input norm is strictly positive. Dividing the quadratic reading by this norm proves [nonnegativity of $c$](spectral/RHSpectralDirections.lean#L30).
3. **Interior sign.** Two orthogonal negative directions would yield two orthogonal interior vectors, excluded by [the recovered interior inequality](spectral/RHSpectralSigns.lean#L33). Three positive directions would give three negative diagonals in the internal convention. Their product is the [norm of the coordinate determinant](spectral/RHSpectralVolume.lean#L36), which cannot be negative. The [two bounds](spectral/RHSpectralIndex.lean#L26) already hold for directions of the quadratic form without any eigenvector hypothesis.
4. **Multiplicity.** [Reality](spectral/RHSpectralEigen.lean#L48) and [orthogonality for distinct eigenvalues](spectral/RHSpectralEigen.lean#L74) follow by pairing and cancellation. For any enumerated orthogonal eigenfamily Lean covers the labels of negative, positive and nonzero eigenvalues by [one, two and three labels respectively](spectral/RHSpectralMultiplicity.lean#L39) on the interior side. The nonzero bound holds on both sides. Different labels with the same eigenvalue count separately. The [Jordan chain theorem](spectral/RHSpectralChain.lean#L23) excludes $(N-c)v=u$ when $u$ is a nonzero eigenvector at $c$.

These statements quantify over the recovered scalar domain. No complete eigenbasis, splitting of every characteristic polynomial, or external identification with the complex numbers is claimed. The proof of rank does not depend on eigenvalues.

## Manuscript scope

[The comparison register](verification/spectral/comparisons.tsv) records the internal spectral bounds in assertion 231. It records only the necessary conditions in 254, 255 and 256. Constructing representatives from a proposed matrix, proving the four-column determinant equivalence, and establishing sufficiency with phase and cross-ratio data remain separate obligations. The choice of evaluation in the [point equation](POINT-RETURN.md) also remains to be justified from the shorter reproduction principle.

## Verification

[The new inventory](verification/spectral/inventory.tsv) tracks 58 theorems and five definitions across 17 modules. All 58 axiom lists are empty. [The empty-kernel replay](verification/spectral/totals.json) checked 16,173 declarations with 89 generated recursors and recorded 12,947 theorem statements. It rejected a corrupted existence proof and an incorrect inventory translation. The full replay ran serially with a peak sampled resident size of 1,826,320 KiB.

[The manuscript inventory](verification/spectral/claims.tsv) links 191 of 198 assertions to the development, including partial results and corrections. Seven remain unmapped. A link alone does not certify a full proof of the corresponding manuscript assertion.

To check the saved evidence, the proof dependencies and the exact examples from the package root, run

```sh
python3 -B audit/check_spectral.py --inventory
python3 -B audit/test_spectral.py
python3 -B audit/test_spectral_examples.py
```

Omit `--inventory` from the first command to repeat the serial Lean replay.
