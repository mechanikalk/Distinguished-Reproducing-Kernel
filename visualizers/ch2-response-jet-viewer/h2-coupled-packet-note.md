# H2 Coupled-Packet Note

This note records the first implementation target for the multi-particle closure
rule in `multiparticle-closure-note.md`.

## Rule being tested

Hydrogen is treated as a Schur-reclosed atomic packet:

```text
H = Schur(proton source + 1s filling).
```

The first molecular test should therefore not place two protons and two
electrons as four independent spatial particles.  Instead:

```text
H2 = coupled block of two reclosed H packets.
```

The packet has two compact-dual nodes:

```text
X_H2 = { (x_1, R_H), (x_2, R_H) }.
```

The block closure matrix is:

```text
M_H2 =
[ M_11  M_12
  M_21  M_22 ].
```

where

```text
M_11 = self-closure of H at x_1
M_22 = self-closure of H at x_2
M_12 = R_H(x_1)^* K_hat(x_1,x_2) P_12 R_H(x_2)
M_21 = conjugate reverse block.
```

For the first implementation:

```text
P_12 = identity
```

This is a same-frame diagnostic.  It is not the final U(2) frame-transport
calculation.

## Expected readout

The effective density/contrast readout should be:

```text
rho_H2(p)
  =
  rho_1(p) + rho_2(p)
  + 2 K_hat(x_1,x_2) sqrt(rho_1(p) rho_2(p)).
```

The cross term is the off-diagonal term of the Hermitian block packet.  It is
the place where a biased two-center cloud can appear.

## A readout

The A panel plots the DRK response term for the selected packet.  For one
Schur-reclosed H packet:

```text
R_A(H) = Omega_(n,k)(Z) K_res Y_k.
```

For the two-node packet, the same-frame A readout is the Hermitian block
expression:

```text
R_A(H2)
  =
a_1 + a_2
+ 2 K_hat(x_1,x_2) sign(a_1 a_2) sqrt(|a_1 a_2|),

where a_i = R_A(H_i).
```

This is not imported molecular-orbital physics.  It is the quadratic readout of
a two-node compact-dual block:

```text
[v1 v2]^* [M11 M12; M21 M22] [v1 v2]
  =
  self_1 + self_2 + cross_12 + cross_21.
```

## Scope of the first implementation

The current viewer implementation should be read as:

```text
H2 coupled packet diagnostic
```

not as a completed molecule theorem.  It checks whether the block-packet rule
can turn two internally reclosed H packets into a two-center closure readout
with a bridge along their compact-dual separation.

The next mathematical upgrades are:

1. Replace same-frame `P_12 = identity` with the U(2) frame comparison.
2. Let the separation be a compact-dual geodesic parameter rather than a fixed
   display-chart offset.
3. Derive the allowed separation by minimizing the full Tk closure residual
   instead of setting it manually.
