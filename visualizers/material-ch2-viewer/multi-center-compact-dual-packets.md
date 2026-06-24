# Multi-Center Compact-Dual Packets

This note records the rule needed before a molecule belongs in the compact-dual
viewer.

## One Object, Two Readings

The compact-dual object is read by the same kernel with opposite signs:

```tex
K_\epsilon(z,w) = (1-\epsilon\langle z,w\rangle)^{-3},
\qquad \epsilon\in\{+1,-1\}.
```

The noncompact CH2 reading uses `epsilon = +1`. The compact CP2 reading uses
`epsilon = -1`.

For one center `c`, the section is just `K_epsilon(z,c)` times the attached
payload. A molecule is not a sum of independent one-center sections.

## Finite Center Packet

Let

```tex
C=(c_1,\ldots,c_m), \qquad c_i\in\mathbb C^2
```

be the finite CP2 center packet. For water,

```tex
C=(c_O,c_{H_1},c_{H_2}).
```

For molecular seeds with an intended 3+1 presentation, the angle and distance
are first specified in the 3+1 readout. The finite 3+1 packet is centered as a
packet, then each centered vector is lifted to the compact-dual coordinates.
The displayed spatial vector is the Hermitian readout of the compact
representative. If `R` is one centered 3+1 vector and `s` is the 3+1 display
scale, choose the compact representative `q` by

```tex
\|q\|^2 = \|R\|/s,
\qquad
H(q)=R/s.
```

The CP2 affine coordinate is then

```tex
c_{\CP} = q / \sqrt{1-\|q\|^2}.
```

The CH2 starting coordinate is not the same affine radius. If

```tex
\|c_{\CP}\|=\tan\tau,
```

then the reciprocal noncompact coordinate uses

```tex
\|c_{\CH}\|=\tanh\tau.
```

Thus the 3+1 distance and angle determine the CP2 seed first; the CH2 seed is
its compact-dual radial translation, not a copied Euclidean molecule.

Form the finite Gram matrix

```tex
G_\epsilon(C)_{ij}=K_\epsilon(c_i,c_j).
```

Each center carries a payload row

```tex
\sigma_i\in\mathcal V,
```

where `V` is the finite channel packet containing theta, A, electron, carrier,
screening, and internal row data. Stack these rows into

```tex
S=(\sigma_1,\ldots,\sigma_m)^T.
```

## Joint Section

The multi-center compact-dual section is

```tex
\Psi_\epsilon(z;C,S)
=
K_\epsilon(z,C)\,G_\epsilon(C)^{-1}S,
```

where

```tex
K_\epsilon(z,C)=
\big(K_\epsilon(z,c_1),\ldots,K_\epsilon(z,c_m)\big).
```

This is the first admissible molecule rule for the viewer. The off-diagonal
terms in `G_epsilon(C)^{-1}` are the molecular coupling terms. If the Gram
matrix is diagonal, the centers decouple and the result is only a pasted
collection of atoms.

## Closure Functional

For a channel metric `M_sigma`, define

```tex
\Omega_\epsilon(C,S)
=
\operatorname{Tr}\left(S^\ast G_\epsilon(C)^{-1}S\,M_\sigma\right).
```

A stable molecular geometry must be obtained from the finite packet:

```tex
\nabla_C \Omega_\epsilon(C,S)=0.
```

The first variation is

```tex
\partial \Omega_\epsilon
=
-\operatorname{Tr}\left(
S^\ast G_\epsilon^{-1}
(\partial G_\epsilon)
G_\epsilon^{-1}
S\,M_\sigma
\right),
```

with

```tex
\partial G_{\epsilon,ij}
=
3\epsilon(1-\epsilon\langle c_i,c_j\rangle)^{-4}
\partial\langle c_i,c_j\rangle.
```

Thus molecular scale and angle are not display choices. They are stationary
data of the finite Gram packet.

## Neutrality

For a neutral molecule, the external A channel may vanish while the internal A
channel remains nonzero. Write

```tex
A=A_{\rm ext}+A_{\rm int},
\qquad
A_{\rm ext}=\Pi_{\mathbf 1}A,
\qquad
A_{\rm int}=A-\Pi_{\mathbf 1}A.
```

The viewer should display the internal finite-center component when the
external component cancels.

## Rendering Rule

The viewer must render `Psi_epsilon`, not hand-drawn bonds:

```tex
\Psi_\epsilon(z)=K_\epsilon(z,C)G_\epsilon(C)^{-1}S.
```

For CP2, render `epsilon=-1`. For CH2, render `epsilon=+1`. A final screen
compression may be used for CH2 because its affine coordinate is unbounded, but
that compression is only a display map after the compact-dual section has been
evaluated.
