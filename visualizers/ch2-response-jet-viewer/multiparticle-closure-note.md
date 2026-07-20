# Multi-Particle Closure Note

This note records the next mathematical correction for the response-jet simulator.
It applies to the current viewer containing the Schur and non-Schur hydrogen
implementations.

## Point of the correction

The simulator has been able to evaluate one compact-dual response row at one
evaluation node.  That is enough for a single electron, photon, quark row, or a
single Schur-reduced atomic filling packet.  It is not enough for a genuine
multi-particle configuration.

The missing structure is not an imported gauge rule.  It is already present in
the homogeneous form of the compact-dual geometry:

```text
CH2 = SU(2,1) / U(2)
CP2 = SU(3)   / U(2)
```

The quotient says that a point is an orbit modulo the frame transformations
that do not move the point.  Therefore:

```text
G/K gives the position.
K = U(2) removes arbitrary local frame choice.
The compact-dual kernel gives pairwise closure coupling.
Tk acts on the whole block packet.
```

## Positions and local frames

A particle position in CH2 should be represented by a coset

```text
x_a = g_a U(2),    g_a in SU(2,1).
```

Changing representatives by

```text
g_a -> g_a k_a,    k_a in U(2)
```

does not move the point.  It only changes the local internal frame.  Thus U(2)
does not place particles in CH2.  Instead, it removes the arbitrary frame choice
after the particle has been placed by the quotient coordinate.

For CP2 the same statement holds with SU(3):

```text
y_a = h_a U(2),    h_a in SU(3).
```

The compact-dual transform must carry the packet between these two readings
without treating them as independent spaces.

## Multi-particle packet

A multi-particle state should be a packet

```text
X = { (x_a, R_a) : a = 1,...,N }
```

where

```text
x_a = compact-dual position node,
R_a = particle response row / closure requirement at that node.
```

The closure matrix is then block-valued:

```text
M =
[ M_ab ].
```

The diagonal blocks are self-closure terms:

```text
M_aa = self closure of row R_a at x_a.
```

The off-diagonal blocks are relational closure terms:

```text
M_ab = closure coupling between R_a at x_a and R_b at x_b.
```

Schematically:

```text
M_ab = R_a^* K_hat(x_a,x_b) P_ab R_b.
```

Here

```text
K_hat(x_a,x_b) = normalized compact-dual pair kernel,
P_ab            = U(2) frame comparison/transport from b to a,
R_a, R_b        = response packets.
```

This is the part that should replace visual overlay/compositing.  A composite
particle is not several single-particle pictures drawn on top of one another.
It is a single block closure problem whose off-diagonal entries encode the
simultaneous requirements.

## Evaluation order

The simulator must evaluate the packet before taking a displayed slice:

```text
1. choose the 2D cut inside z=(z_1,z_2) in C^2:
     z_1 = x + 0 i,
     z_2 = 0 + y i,
2. build M_ab(p) for that sampled compact-dual point p,
3. apply T_K to the whole matrix packet,
4. compute the four-component response packet V_4(p) and the Tk closure readout,
5. display the selected entry of that finished table.
```

The selected sector is therefore a projection of the finished packet, not an
instruction to build a separate scalar formula.  For two-node diagnostics the
first implemented block is:

```text
M_pair =
[ 1       K_hat(x_1,x_2)
  K_hat(x_1,x_2)  1     ].
```

Every readout for H2 and H2+ is taken from this same block after the same
matrix/T_K/V_4 evaluation path.

## CH2 pair kernel

In the CH2 reading the pair coupling should be built from the normalized ball
kernel.  In affine coordinates:

```text
K_CH(z_a,z_b) = (1 - <z_a,z_b>)^(-3).
```

A normalized relation strength is:

```text
K_hat_CH(a,b)
  =
  [ sqrt((1 - |z_a|^2)(1 - |z_b|^2)) / (1 - <z_a,z_b>) ]^3.
```

This keeps the coupling intrinsic to CH2 and avoids treating finite point data
as a Euclidean overlay.

## CP2 pair kernel

In the CP2 reading the same compact-dual datum is read with the compact sign:

```text
K_CP(u_a,u_b) = (1 + <u_a,u_b>)^(-3).
```

For finite Hermitian packet diagnostics, the positive projective comparison uses
the normalized Hermitian pair modulus:

```text
eta(a,b)
  =
  |h(Z_a,Z_b)|^2 / (h(Z_a,Z_a) h(Z_b,Z_b)).
```

The simulator should distinguish these roles:

```text
fixed signed kernel       = compact-dual closure datum,
positive Hermitian packet = compact CP2 finite diagnostic/readout.
```

## Proton and hydrogen implications

For a proton, the three quark requirements may begin at a shared compact-dual
node if the model is testing whether the packet spreads under closure:

```text
x_u1 = x_u2 = x_d.
```

But even at one node the proton is not three independent rendered rows.  It is a
single block packet with three simultaneous response entries and nontrivial
internal off-diagonal closure couplings.

For hydrogen, there are two distinct useful modes already in the viewer:

```text
Hydrogen              = Schur-reduced atomic filling packet.
Hydrogen (not Schur)  = unreduced proton + electron diagnostic packet.
```

The Schur packet is the correct atomic filling readout.  The non-Schur packet is
still useful as a diagnostic because it exposes whether the simultaneous
proton/electron closure block has been implemented honestly.

The next hydrogen implementation should not throw away the nucleus, and should
not simply overlay proton and electron pictures.  It should form a block packet:

```text
X_H = { (x_p, R_p), (x_e, R_e) }
```

with

```text
M_H =
[ M_pp  M_pe
  M_ep  M_ee ].
```

Then the Schur-reduced hydrogen filling packet should be read from the closure
of this block, not imposed as a visual scale adjustment.

## Implementation direction

1. Keep single-row rendering as the diagonal-block diagnostic.
2. Add a packet evaluator that accepts multiple rows and compact-dual positions.
3. Build the full block matrix M_ab before applying Tk.
4. Use U(2) only for frame comparison/removal of arbitrary local frame choice.
5. Use the normalized compact-dual pair kernel for off-diagonal closure.
6. Treat Schur reduction as a derived packet readout from the block closure.

This gives the simulator a DRK-native path from single rows to composites,
atoms, and dynamic analysis without importing classical gauge or overlay rules.
