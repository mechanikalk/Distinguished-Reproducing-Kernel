# Spinor coupling, the null boundary, and additional modes

Calculation accompanying *The CH²/CP² Compact Dual: Quantum States,
Symmetries, and Lorentzian Geometry*. 18 September 2026.

Scope correction: the requested target is mass **decoupling**. The focused
follow-up is [A mass-decoupling candidate](mass-decoupling-candidate.md),
which retains the massive sector and tests whether its influence switches
off. The calculations below concern the broader mass-generation question
and are retained as background.

This calculation answers two questions: can the native spinor structure
give existing modes mass, and does doing so require additional particles?
It distinguishes the operator already specified in the manuscript from
explicit mass extensions tested below. The manuscript itself is unchanged.

The results are concrete. The native compact Dirac coupling has ten exact
zero modes and an infinite nonzero spectrum. A mass extension can lift the
existing modes without enlarging their state space. The noncompact frame
has a determinant that vanishes at its ideal boundary, providing a precise
spinor rank transition. Identifying that determinant with a physical mass
requires a momentum normalization and a dynamical coupling; these are not
fixed by the determinant identity alone.

## 1. The coupling already supplied by the kernel

Use the manuscript's conventions, with holomorphic sectional curvature
±1, and put

\[
d_\varepsilon=1+\varepsilon z^\dagger z,\qquad
K_\varepsilon(z,z)=d_\varepsilon^{3\varepsilon},\qquad
h_L=K_\varepsilon(z,z)^{-1}.
\]

The induced Chern connection, in a holomorphic line frame, is

\[
\mathcal A_\varepsilon=-3\frac{\bar z_1\,dz_1+\bar z_2\,dz_2}
 {d_\varepsilon},\qquad
\mathcal F_\varepsilon
=3\sum h^{(\varepsilon)}_{i\bar j}\,dz_i\wedge d\bar z_j
=-\frac{3i}{2}\omega_\varepsilon.
\]

Thus the line curvature is nonzero, including on the noncompact branch.
It is a constant multiple of the Kähler form; the affine coefficients
becoming singular at the ball boundary do not mean the intrinsic curvature
switches off there.

On CP² the operator used in the manuscript is

\[
D_3=\sqrt2(\bar\partial_{\mathcal O(3)}+
                    \bar\partial_{\mathcal O(3)}^*),\qquad
S_3=\Lambda^{0,*}T^*\mathbb{CP}^2\otimes\mathcal O(3).
\]

An orthonormal basis of its holomorphic cubic space in the affine chart is

\[
s_{ab}(z)=\sqrt{\frac{3!}{a!b!(3-a-b)!}}z_1^az_2^b,
\qquad a,b\geq0,\quad a+b\leq3,
\]

with inner product

\[
\langle f,g\rangle=\frac{20}{\pi^2}
\int_{\mathbb C^2}\frac{\bar f g}{(1+|z|^2)^6}\,d^4z.
\]

Every basis element obeys \(\bar\partial s_{ab}=0\), and
\(\bar\partial^*\) annihilates degree-zero forms. If \(P_3\) projects onto
this ten-dimensional space, the exact projected coupling is therefore

\[
\boxed{D_3s_{ab}=0,\qquad P_3D_3P_3=0_{10\times10}.}
\]

There are no higher-degree harmonic forms with these coefficients.
Consequently twisting by \(\mathcal O(3)\) supplies these modes but gives
them no mass through the eigenvalues of \(D_3\). This uses the complete
twisted operator, including its connection and curvature, rather than a
curvature term considered in isolation. Projective-space cohomology gives
\(H^1(\mathcal O(3))=H^2(\mathcal O(3))=0\).
[Projective-space cohomology](https://stacks.math.columbia.edu/tag/01XS).

## 2. What changing the twist can and cannot do

The index is

\[
\operatorname{ind}D_3^+
=\int_{\mathbb{CP}^2}e^{3H}
  \left(1+\tfrac32H+H^2\right)
=1+\tfrac92+\tfrac92=10,
\qquad \int H^2=1.
\]

Any smooth, self-adjoint, parity-odd zeroth-order perturbation on the same
compact bundle leaves this index unchanged. It cannot remove all zero
modes: at least ten net positive-parity zero modes remain, although their
wavefunctions can change. This is a statement about the compact operator
and its even/odd form grading. That grading has not been identified with
physical left/right Lorentz chirality.
[Dirac operators and index theory](https://web.math.ucsb.edu/~dai/book.pdf).

There is an additional symmetry restriction. At a basepoint the isotropy
element is \(\operatorname{diag}(B,(\det B)^{-1})\), with \(B\in U(2)\).
On form degrees 0, 1, 2 the fibers of \(S_3\) transform as

\[
(\det B)^3,\qquad B\otimes(\det B)^4,\qquad(\det B)^6.
\]

For \(B=e^{i\theta}I_2\), their weights are 6, 9, 12. No invariant linear
map connects the even weights 6 or 12 to the odd weight 9. Hence there is
no nonzero SU(3)-equivariant, parity-odd zeroth-order addition on this
bundle. The result concerns additions with the same principal symbol;
it does not classify every possible higher-order or nonlocal operator.

Two explicit checks help interpret “twisting.” A unitary phase change
\(D'=U^{-1}D_3U\) preserves the entire spectrum. A smooth real scalar
deformation

\[
\bar\partial_f=e^{-f}\bar\partial e^f,
\qquad D_f=\sqrt2(\bar\partial_f+\bar\partial_f^*)
\]

still has the ten exact zero modes \(e^{-f}s_{ab}\). Its complex is
isomorphic to the original one, so its harmonic-space dimension is still
ten. Singular profiles or boundary-domain changes require a different
analysis and are not covered by this compact index argument.

## 3. Full compact spectrum

In the manuscript's curvature units the two nonzero spectral families are

\[
\begin{array}{lll}
\lambda_{A,\ell}=\pm\sqrt{\ell(\ell+5)},&
d_{A,\ell}=\frac{(\ell+1)(\ell+4)(2\ell+5)}2,&\ell\geq1,\\[3pt]
\lambda_{B,j}=\pm\sqrt{(j+2)(j+6)},&
d_{B,j}=\frac{(j+1)(j+7)(2j+8)}2,&j\geq0.
\end{array}
\]

Each listed multiplicity applies separately to each sign. Family A couples
degrees 0 and 1; family B couples degrees 1 and 2. In addition there are
ten zero modes. These are the specialization to CP² with twisting degree
3 of the twisted Dolbeault/Dirac spectrum; the monopole charge convention
in the cited paper is \(q=3+3/2\).
[Bykov and Smilga, §§3.3–3.5](https://doi.org/10.21468/SciPostPhys.15.5.195).

| \(\lambda^2\) | \(\lambda\) | Multiplicity per sign |
|---:|---:|---:|
| 0 | 0 | 10 total |
| 6 | \(\pm\sqrt6\) | 35 |
| 12 | \(\pm\sqrt{12}\) | 28 |
| 14 | \(\pm\sqrt{14}\) | 81 |
| 21 | \(\pm\sqrt{21}\) | 80 |
| 24 | \(\pm\sqrt{24}\) | 154 |

For a direct normalization check, on degree-zero sections of \(\mathcal O(k)\)
the squared Dirac operator is

\[
L_k=(1+|z|^2)\left[
-\sum_{i,j}(\delta_{ij}+z_i\bar z_j)\partial_i\partial_{\bar j}
+k\sum_j\bar z_j\partial_{\bar j}\right].
\]

For family A, applying \(L_3\) to
\(z_1^{\ell+3}\bar z_2^\ell/(1+|z|^2)^\ell\) gives
\(\ell(\ell+5)\) times the section. Degree-two modes are related by the
Hodge/Serre duality to degree-zero modes with line \(\mathcal O(-6)\);
applying \(L_{-6}\) to
\(z_1^j\bar z_2^{j+6}/(1+|z|^2)^{j+6}\) gives
\((j+2)(j+6)\) times the section. Their representation dimensions follow
from \(\dim(p,q)=(p+1)(q+1)(p+q+2)/2\).

If the metric is rescaled to \(R^2g\), all Dirac eigenvalues are divided by
\(R\). Under a compactification interpretation their corresponding rest
energies would be \(mc^2=\hbar c|\lambda|/R\). Neither that interpretation
nor a physical value of \(R\) is specified by the present manuscript.

## 4. An explicit mass extension without extra coordinates

Let \(\Gamma=(-1)^{\text{form degree}}\). It is intrinsic, and
\(\{D_3,\Gamma\}=0\). For a constant real parameter \(a\), define

\[
\mathcal D_a=D_3+a\Gamma.
\]

This is a concrete additional coupling on the same state space. Its
spectrum can be calculated exactly:

\[
\mathcal D_a^2=D_3^2+a^2,
\qquad
\left.\mathcal D_a\right|_{\ker D_3}=aI_{10},
\qquad
\lambda\ne0:\quad\lambda\mapsto\pm\sqrt{\lambda^2+a^2}.
\]

On each paired nonzero eigenspace this is the diagonalization of
\(\left(\begin{smallmatrix}a&\lambda\\\lambda&-a\end{smallmatrix}\right)\).
It lifts the ten zero eigenvalues and adds no state-space dimensions. It
does not contradict the index statement: \(\mathcal D_a\) is no longer
odd under \(\Gamma\). The kernel determines \(D_3\) and \(\Gamma\), but
does not determine the coefficient \(a\) or identify this extension with
a physical fermion mass term.

For a position-dependent coefficient, an extra term is present:

\[
(D_3+a(x)\Gamma)^2
=D_3^2+a(x)^2+c(da)\Gamma,
\qquad [D_3,a]=c(da).
\]

Therefore a boundary profile must be analyzed with its derivative term;
substituting a varying coefficient into the constant spectrum is invalid.

## 5. A native frame that becomes null at the ball boundary

This part gives a particularly direct realization of the proposed boundary.
Write \(Z=(z,1)\), let
\(J_- =\operatorname{diag}(1,1,-1)\), and set

\[
\delta=1-z^\dagger z>0,\qquad E_Z=Z^{\perp_{J_-}}.
\]

The two-frame used in the manuscript is \(E_Z\). Every vector in it can be
written as \(T_zv=(v,z^\dagger v)\), so its induced Gram matrix is

\[
\boxed{G(z)=T_z^\dagger J_-T_z=I_2-zz^\dagger,
\qquad\det G=\delta.}
\]

This follows directly from the Hermitian complement construction, without
choosing a new interaction. Its eigenvalues are 1 and \(\delta\): positive
inside the ball and rank one at its boundary. In the convention
\(ds^2=4\,dz^\dagger\mathsf H_-dz\), the metric matrix also satisfies

\[
\mathsf H_-=\frac{\delta I_2+zz^\dagger}{\delta^2},
\qquad \mathsf H_-^{-1}=\delta G.
\]

The compact counterpart, using the positive ambient Hermitian form, is
\(G_+=I_2+zz^\dagger\), with determinant \(1+|z|^2\). The corresponding
Hermitian complement and ball/null-line definitions are described in
[Kreder, *Universal Hermitian Projective Calculus for CH²*](https://doi.org/10.48550/arXiv.2606.26129).

There is an explicit smooth positive square root on the ball:

\[
B(z)=G^{1/2}=I_2-\frac{zz^\dagger}{1+\sqrt\delta},\qquad
B B^\dagger=G,\qquad\det B=\sqrt\delta.
\]

Let its two columns be \(\lambda\) and \(\mu\). Then

\[
G=\lambda\lambda^\dagger+\mu\mu^\dagger,
\qquad
\left|\lambda_1\mu_2-\lambda_2\mu_1\right|^2=\delta.
\]

Thus the antisymmetric pairing of the two spinors vanishes exactly at
the boundary, where the columns become linearly dependent. An overall
spinor phase cannot produce this rank change. It is a degeneration of
the relative two-spinor frame. Using two spinors to factor one massive
momentum is standard and does not mean two particle species.
[Arkani-Hamed, Huang and Huang, §2](https://arxiv.org/abs/1709.04891).

## 6. The normalization decides whether mass vanishes

For this section use \(c=1\). A Hermitian momentum matrix
\(P=p^0I+\boldsymbol p\cdot\boldsymbol\sigma\) obeys
\(\det P=m^2\). Two explicit choices illustrate what the boundary proves.

**Fixed affine scale:** choose \(P=p_*G\), where \(p_*>0\) has momentum
units. Then

\[
m=p_*\sqrt\delta,\qquad
p^0=\frac{p_*}{2}(1+\delta),\qquad
|\boldsymbol p|=\frac{p_*}{2}(1-\delta).
\]

Here the boundary is a finite-energy, massless limit. With the kernel
contrast \(\Theta=\tfrac12\log K_-(z,z)=-\tfrac32\log\delta\),
the mass profile is \(m=p_*e^{-\Theta/3}\).

**Fixed determinant:** choose instead \(P=m_*G/\sqrt\delta\). Then

\[
\det P=m_*^2,\qquad
p^0=m_*\cosh\eta,\qquad
|\boldsymbol p|=m_*\sinh\eta,\qquad
\eta=-\tfrac12\log\delta=\Theta/3.
\]

This describes constant rest mass with an unbounded boost as the boundary
is approached. The normalized momentum direction tends to a null
direction, while the unnormalized momentum has no finite boundary limit.
Equivalently \(B/\delta^{1/4}\) has determinant one throughout the interior.

Both choices use the same geometric \(G\). The fixed determinant of the
kernel's reproduction operator is a determinant on a different space;
identifying it with either the momentum or the two-frame normalization
requires an explicit map. No such identification is made here.

Also, \(G(e^{i\theta}z)=G(z)\). This construction forgets the Hopf phase
and does not identify the entire four-real-dimensional ball with a
four-dimensional spacetime. In curvature −1 units the radial distance is
\(\ell=2\operatorname{artanh}|z|\), so the ideal boundary is infinitely
far away in the positive Kähler metric. It is not a Lorentzian hypersurface
in that metric, or an existing glued interface with CP².

## 7. Test a boundary-dependent left/right coupling

To test the proposed mechanism, take the explicit candidate

\[
M(z)=m_0\det B(z)=m_0\sqrt{1-|z|^2}.
\]

This is a proposed identification, not a term derived in the manuscript.
It uses the two-spinor pairing above and a new mass scale \(m_0\).
Suppose two already-existing Lorentz Weyl components have compatible
internal transformation laws. At fixed \(z\), their local Dirac
Hamiltonian can be written

\[
H(\boldsymbol p,z)=
\begin{pmatrix}
-\boldsymbol\sigma\cdot\boldsymbol p&M(z)I_2\\
\overline{M(z)}I_2&\boldsymbol\sigma\cdot\boldsymbol p
\end{pmatrix}.
\]

Direct multiplication and diagonalization give

\[
\boxed{H^2=(|\boldsymbol p|^2+|M|^2)I_4,\qquad
\det(EI_4-H)=[E^2-|\boldsymbol p|^2-|M|^2]^2.}
\]

For this candidate,

\[
E^2=|\boldsymbol p|^2+m_0^2(1-|z|^2).
\]

It makes the existing pair massive in the interior and massless at the
boundary; it introduces no additional local dispersion branches. The
twofold degeneracy is spin, and the positive/negative energy branches
have the usual particle/antiparticle interpretation after quantization.
The calculation does not add an independently fluctuating scalar.

This frozen-parameter result is not a global boundary spectrum. If a map
\(z=z(x)\) to physical spacetime is specified, a real profile gives

\[
H^2=-\nabla^2+M(x)^2-i\sum_i\alpha^i\beta\,\partial_iM.
\]

Localized modes then depend on the profile, the domain, and boundary
conditions. CP² is closed, and the CH² ideal boundary is not yet supplied
with this physical spacetime dynamics. Vanishing at a boundary alone is
not a demonstration of domain-wall trapping or an extra boundary particle.

The physical representation table supplies another concrete restriction.
For its five left-handed multiplets the integer charges \(q=6Y\) are
\(1,-4,2,-3,6\). No two sum to zero, so there is no invariant bare
bilinear mass among these multiplets while the full group is unbroken.
A neutral radial scalar such as \(\sqrt\delta\) cannot correct this.
A weak doublet with \(q=3\), for example, allows the familiar contractions

\[
q_Lu_R^cH:\ 1-4+3=0,\quad
q_Ld_R^cH^*:\ 1+2-3=0,\quad
\ell_Le_R^cH^*:\ -3+6-3=0.
\]

Their color and weak indices can also be contracted to singlets. The
weak doublet representation is available in the manuscript's data, but
the representation alone is not a selected nonzero section or its
coupling. A geometrically induced section could supply it; its existence,
profile, and dynamics must be shown. These charge restrictions concern
the physical representation table, which is not the same ten-dimensional
space as the cubic Dirac kernel.

## 8. Answers and scope

**Does the native twist give mass to the existing compact kernel modes?**
No: their exact \(D_3\) coupling matrix is zero. The explicit extension
\(D_3+a\Gamma\) lifts them on the same state space, but introduces a
coefficient not fixed by the kernel. The boundary pairing supplies a
precise candidate profile, and the local Dirac test gives the dispersion
above. Neither calculation establishes that profile as the physical mass
operator of the complete compact-dual theory.

**Does coupling force extra particles?** No new degrees of freedom are
needed for the grading extension or for a coupling between compatible
Weyl components already present. A prescribed geometric coefficient is
not an additional propagating scalar. However, the full compact operator
already has infinitely many nonzero eigenmodes. If these are all admitted
as propagating four-dimensional modes, there is an additional tower.
Whether they are physical particles is a choice of dynamics and state
admissibility not answered by the symmetry table. No specific extra
particle species, mass in GeV, or boundary-localized particle follows
from these calculations.

The strongest boundary conclusion is an exact one: the native complement
frame loses rank at the CH² ideal boundary, and its antisymmetric
two-spinor pairing vanishes there. A massless boundary interpretation is
compatible with it. A constant-mass, infinite-boost interpretation is
also compatible with it. The dynamical momentum identification must
distinguish them.

## Reproducibility

`verification/check_spinor_coupling.py` passed 84 exact checks. It verifies the connection/curvature
coefficients, cubic normalization and annihilation, index arithmetic,
isotropy weights, representative spectral equations, complement Gram
matrix, square root and determinant, both momentum normalizations,
Dirac dispersion polynomial, and mass-term charge selection. It writes
`verification/spinor-coupling-results.json` and the first spectral levels
to `analysis/compact-dirac-spectrum.csv`.

The symbolic checks verify these finite calculations. Completeness of the
spectrum and index stability use the stated analytic results; the script
is not a proof of a physical state-selection or mass-generation law.
