# H2+ Shared-Electron Packet Note

This note records the first two-source/one-electron diagnostic in the response
jet viewer.

## Packet

H2+ is not represented as two hydrogen packets.  It is represented as two proton
source nodes coupled to one shared electron filling entry:

```text
X_H2+ = { (x_1,S_p), (x_2,S_p), e_(0,0) }.
```

The block matrix being tested is:

```text
M_H2+ =
[ S_11  S_12  B_1e
  S_21  S_22  B_2e
  B_e1  B_e2  H_e  ].
```

The current implementation is a same-frame diagnostic:

```text
P_12 = identity.
```

The U(2) frame comparison is not yet applied.

## Shared Electron Response

The electron entry is the hydrogen 1s entry:

```text
n = 0
k = 0
s = n+k+1 = 1
Lambda = s(s+2) = 3
Omega = alpha_* / 3.
```

Each source node gives a local response:

```text
K_i(p) = K_res(p relative to x_i).
```

The two-source response is the compact-dual block readout:

```text
K_pair(p)
  =
  K_1(p) + K_2(p)
  + 2 K_hat(x_1,x_2) sqrt(K_1(p) K_2(p)).
```

Because H2+ has one electron entry shared by two source nodes, the coefficient
vector is normalized:

```text
c = (1,1)/sqrt(2).
```

Thus the one-electron shared readout is:

```text
K_shared(p) = c^* K_pair(p) c
            = (1/2) K_pair(p).
```

The displayed DRK terms are:

```text
R_Theta(H2+)  = s K_shared
R_A(H2+)      = Omega K_shared
R_ATheta(H2+) = -Omega K_shared
R_rep(H2+)    = (1/2) K_shared
R_Tk(H2+)     = |(s - Omega) K_shared|.
```

This is the smallest diagnostic for whether one electron closure row can be
read against two compact-dual source nodes without duplicating the electron.
