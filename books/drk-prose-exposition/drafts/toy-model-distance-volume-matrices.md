# Toy Model: Distance, Volume, And One Absorber

This is not the theorem. It is a small matrix model for the intuition behind the boundary absorber
argument.

## Two Questions

Let a state-difference be a vector \(v\in\mathbb R^2\). Let a positive matrix \(G\) define the
comparison geometry:

$$
d_G^2(v)=v^TGv.
$$

The same matrix also determines a volume scale:

$$
\mathrm{Vol}(G)=\sqrt{\det G}.
$$

So there are two readings of the same geometric object:

```text
distance/comparison:  v^TGv
volume/measure:       sqrt(det G)
```

In DRK language, the first is the geometry question. The second is the magnitude/measure response
that belongs in the richer closed state \(\Sigma'\).

## First-Order Evaluation

Start at

$$
G=I.
$$

Let evaluation produce a small response

$$
G_\varepsilon=I+\varepsilon H,
$$

where \(H\) is a symmetric \(2\times2\) matrix.

To first order, the distance response is

$$
\delta d^2(v)=v^THv.
$$

The volume response is

$$
\delta\log\mathrm{Vol}
=\frac12\operatorname{tr}H.
$$

Exact absorption means these two readings do not disagree. The comparison side and the volume side
must pass through the same native response channel. If they disagree, the mismatch cannot live
purely in the produced state; it reflects back into the rule-object.

## Bad Case: Directional Mismatch

Take

$$
H=
\begin{pmatrix}
1&0\\
0&-1
\end{pmatrix}.
$$

Then

$$
\delta d^2(e_1)=1,\qquad
\delta d^2(e_2)=-1.
$$

But

$$
\delta\log\mathrm{Vol}
=\frac12\operatorname{tr}H
=0.
$$

The distance geometry changes in opposite ways along two directions, while the volume response sees
no net change. This is not a single native absorber. A rule would have to choose which direction
matters, or add a counterterm, or let the mismatch remain. All three are external bookkeeping.

## Bad Case: Extra Channel

Take

$$
H=
\begin{pmatrix}
1&0\\
0&0
\end{pmatrix}.
$$

Then

$$
\delta d^2(e_1)=1,\qquad
\delta d^2(e_2)=0,
$$

while

$$
\delta\log\mathrm{Vol}=\frac12.
$$

The geometry has selected one axis. But nothing intrinsic to \(I\) chose that axis. To use this
response as closure, the model would need an externally supplied projection onto \(e_1\). That is
exactly the kind of move DRK forbids.

## Good Toy Case: One Isotropic Channel

Take

$$
H=\lambda I
=
\begin{pmatrix}
\lambda&0\\
0&\lambda
\end{pmatrix}.
$$

Then for every unit vector \(v\),

$$
\delta d^2(v)=\lambda.
$$

The distance response is the same in every direction. There is no hidden choice of axis.

The volume response is

$$
\delta\log\mathrm{Vol}
=\frac12\operatorname{tr}(\lambda I)
=\lambda.
$$

So in this \(2\times2\) toy model:

$$
\text{distance response}=\text{volume response}=\lambda.
$$

This is the simple picture of exact absorption. The comparison geometry and the volume geometry
change through the same first-order channel. The response can be carried by the produced state
\(\Sigma'\) without changing the rule-object.

## Why Dimension Two Appears In The Toy

In \(m\) real dimensions, the same isotropic response \(H=\lambda I_m\) gives

$$
\delta d^2(v)=\lambda
$$

for every unit vector, but

$$
\delta\log\mathrm{Vol}
=\frac12\operatorname{tr}(\lambda I_m)
=\frac m2\lambda.
$$

Distance response and volume response agree without extra scaling only when

$$
\frac m2=1,
$$

so

$$
m=2.
$$

This is only a toy calculation, but it captures the intuition: once the response must be a single
native channel, dimension is no longer free. Extra directions produce extra volume response unless
some external projection or counterterm is introduced.

For the actual hybrid paper, the boundary count is expressed after complex field selection as

$$
\dim_{\mathbb C}E_\partial=n-1.
$$

Exact closure supplies one absorber line and exhausts the admissible first boundary response:

$$
E_\partial=\mathcal L_R.
$$

Thus

$$
n-1=1,
$$

so

$$
n=2.
$$

The toy model says the same thing in smaller language: one native response channel leaves no room
for extra independent directions.

## The Complex Phase Matrix

The good \(2\times2\) case has a native complex direction:

$$
J=
\begin{pmatrix}
0&-1\\
1&0
\end{pmatrix},
\qquad
J^2=-I.
$$

Its exponential is the rotation matrix

$$
e^{\theta J}
=
\begin{pmatrix}
\cos\theta&-\sin\theta\\
\sin\theta&\cos\theta
\end{pmatrix}.
$$

At half-return,

$$
e^{\pi J}=-I,
$$

or

$$
e^{\pi J}+I=0.
$$

This is the matrix toy version of the native Euler identity:

$$
\operatorname{Exp}_K(\pi_KJ_K)+I=0.
$$

The interpretation is:

- \(e\) belongs to the exponential contrast/hyperbolic response;
- \(J\) is the complex direction selected by the single native absorber;
- \(\pi\) is the half-return that marries the phase cycle to the complex direction.

## One-Sentence Intuition

Exact closure requires the distance response and volume response to pass through the same native
first-order channel. If they do not, the mismatch either changes the kernel, leaves an unabsorbed
state response, or requires an external projection. In the simplest matrix model, the only clean
case is the \(2\times2\) isotropic channel with its native complex structure.
