# Compact-Dual Response Jet Viewer

This visualizer is a stripped-down response-jet viewer. It replaces the material
and particle-specific display with the primitive response object:

```text
state p
sector sigma
contrast energy E_sigma(p)
response jet J_Tk(p) = { E, dE, Hess(E), R_Tk }
```

For the current multi-row direction, especially the Schur and non-Schur
hydrogen implementations, see
[`multiparticle-closure-note.md`](multiparticle-closure-note.md). That note
records the intended block-matrix construction: quotient positions, U(2) frame
comparison, compact-dual pair couplings, and Tk closure on the whole packet.
The first implementation of that direction is recorded in
[`h2-coupled-packet-note.md`](h2-coupled-packet-note.md). The first
two-source/one-electron calibration packet is recorded in
[`h2-plus-shared-electron-note.md`](h2-plus-shared-electron-note.md).

The field-like pictures are not primitive fields. They are readouts of the
contrast response:

```text
force readout:
  F_sigma(p) = - grad_g E_sigma(p)

closure update:
  delta_Tk(p) = step * F_sigma(p)
  p_next      = p + delta_Tk(p)
  R_Tk        = E(p_next) - E(p)
```

## Evaluator Order

The renderer does not build a different scalar formula for each displayed
slice.  The canvas first selects a two-dimensional cut inside the four real
coordinates of the compact-dual point:

```text
z = (z_1,z_2) in C^2
z_1 = x + 0 i
z_2 = 0 + y i
```

The inactive coordinates are held fixed at zero for this cut.  The selected
presentation maps this four-coordinate point into CH2, CP2, or the 3+1
Hermitian-square readout.  The DRK packet is then evaluated:

```text
packet(p) = full row/block closure packet at the sampled point p.
```

The implementation then assembles the response matrix and applies the same
closure pass before any displayed cut is selected:

```text
M_packet(p) -> T_K(M_packet)(p) -> V_4(p) -> readouts(p).
```

Here `V_4` is the four-component response packet carried by the displayed
coordinates, and `Tk` is the closure readout attached by the same pass:

```text
V_4(p) = {
  theta, A, ATheta, rep
}.

readouts(p) = { V_4(p), Tk(p) }.
```

The selected view only chooses one entry from this finished table.  For
two-node packets such as H2 and H2+, the implementation first builds the
two-node block

```text
M = [ 1       K_hat
      K_hat  1     ]
```

and then evaluates every sector readout from the same block through the same
matrix/T_K/V_4 path.

## Presentations

The same state packet can be shown in three presentations.

```text
CH2:
  epsilon = +1
  display radius chi in [0,infinity)
  intrinsic ball radius rho = tanh(chi)
  B_epsilon(z,z) = 1 - rho^2
  Theta_CH = -(3/2) log(1 - rho^2)
           = 3 log cosh(chi)

CP2:
  epsilon = -1
  display radius psi in [0,pi/2)
  compact response radius q = sin(psi)
  affine radius rho = tan(psi)
  B_epsilon(z,z) = 1 + rho^2
  Theta_CP = (3/2) log(1 + rho^2)
           = -3 log cos(psi)

The visualizer deliberately does not use the same radial coordinate for these
two readings. In CH2 a finite display window is finite geodesic depth and the
ideal boundary remains at infinity. In CP2 the finite projective closure occurs
at psi=pi/2, so the closure ring is a finite compact endpoint rather than a
noncompact boundary wall.

3+1:
  canvas coordinates are X3,X2 in an unbounded spatial chart
  compact spatial readout:
    R = sqrt(X2^2 + X3^2)
    S = tanh(R)
    (V3,V2) = (tanh(R)/R)(X3,X2)
    beta = atan2(V2,V3)
  recover q = (u, i v) by
    u^2 = (S + V3)/2
    v^2 = (S - V3)/2
  q q^dagger = (1/2) S I + (1/2) sum V_i sigma_i
  S  = u^2 + v^2 <= 1
  V1 = 0
  V2 = 2uv
  V3 = u^2 - v^2
  Theta_3+1 = (3/2) log(1 + S)
```

The 3+1 panel is therefore not an independent radial formula. It is the
Hermitian-square projection of the normalized compact tangent frame into
rotational components plus the invariant scalar. On this two-dimensional
spatial slice the projected reading lies on the null relation
`S^2 = V1^2 + V2^2 + V3^2`.
The visible canvas is not clipped to the compact endpoint; the unbounded
spatial chart approaches the compact endpoint smoothly as `R` grows.
The 3+1 phase readout uses the projected bilinear phase `beta`, not a
square-root half-angle of `q`; this avoids introducing a branch cut into the
spatial presentation.

## Sectors

The viewer reads sectors through the selected DRK response row or response
packet. The current particle/packet choices are electron, up quark, down quark,
proton, hydrogen, H2 coupled packet, H2+ shared electron, hydrogen 2p (Schur), carbon (Schur),
hydrogen (not Schur), and photon. Hydrogen is an atomic filling packet, not a
free particle row; H2 coupled packet is the first same-frame two-node block
diagnostic; H2+ shared electron is the first two-source/one-electron packet;
Hydrogen 2p (Schur) is the first angular Schur-reduced cloud diagnostic; Carbon
(Schur) is the first multi-entry atomic packet; Hydrogen (not Schur) preserves
the unreduced neutral diagnostic packet.

```text
electron row:
  H_AA = -omega^2
  H_ThetaTheta = +mu^2
  H_(u|A)(lambda) = H_uu + |H_uA|^2/(omega^2 + lambda)
  H_ATheta couples phase/charge depth to radial contrast in the jet
  Q = -1 phase winding
  Theta_e != 0

  packet matrix over (u, A, Theta):
    [ H_uu      H_uA        H_uTheta ]
    [ H_Au     -omega^2     H_ATheta ]
    [ H_Thetau H_ThetaA    +mu^2    ]

photon row:
  Psi_gamma = exp(J_K vartheta) Psi_0
  J_K^2 = -1
  D_A D_A Psi_gamma = -omega^2 Psi_gamma
  Theta_gamma = 0
  H_ATheta = 0
  H_uA = 0

quark rows:
  carrier V = C^3
  frame E = C^2
  carrier row = triplet
  spin frame = spinor
  locked charges:
    up:   Q = +2/3 = 4/6,  determinant-lock numerator m = 4
    down: Q = -1/3 = -2/6, determinant-lock numerator m = -2
  H_AA = -omega^2
  H_ThetaTheta = +mu^2
  H_(u|A)(lambda) = H_uu + |H_uA|^2/(omega^2 + lambda)
  H_ATheta couples phase/charge depth to radial contrast in the jet
  H_CC = (3/4) C2 on the non-singlet carrier
  C2(fundamental) = 4/3
  H_CC = 1 in normalized compact-dual units

proton packet:
  p = simultaneous closure of (u, u, d)
  canonical determinant basis:
    c1 = e1
    c2 = e2
    c3 = e3
  determinant line:
    D = c1 wedge c2 wedge c3 in Lambda^3 V
  visible carrier = singlet determinant line
  locked charge:
    m_total = 4 + 4 - 2 = 6
    Q_total = 6/6 = +1

  block matrix:
    H_p =
      [ H_up      0         0        B_1D ]
      [ 0         H_up      0        B_2D ]
      [ 0         0         H_down   B_3D ]
      [ B_D1      B_D2      B_D3     H_DD ]

  B_iD = D_Ci D_D T_K enforces C1 wedge C2 wedge C3 = D

hydrogen atomic filling packet:
  resolved source:
    proton packet p = simultaneous closure of (u,u,d)
    determinant numerator m_p = +6
    source charge Z = m_p/6 = 1

  Schur-reduced atomic entry:
    electron mode (n,k) = (0,0)
    s = n+k+1 = 1
    Lambda = s(s+2) = 3
    w_n = n+1 = 1
    Omega_(0,0)(1) = alpha_* / 3

  readout:
    the proton is kept as the determinant source channel;
    the viewer renders the single 1s CH2 filling entry after reduction,
    not a proton/electron overlay.

hydrogen 2p (Schur) diagnostic:
  same resolved proton source:
    source charge Z = 1

  angular Schur-reduced entry:
    electron mode (n,k) = (0,1)
    ell = n+k = 1
    s = n+k+1 = 2
    Lambda = s(s+2) = 8
    w_n = n+1 = 1
    Omega_(0,1)(1) = alpha_* / 8

  angular factor:
    Y_1 = rho cos(phi - tau)

  readout:
    this is not the hydrogen ground state; it is the first
    non-spherical Schur-reduced filling mode.

H2 coupled packet diagnostic:
  two reclosed H packets:
    X_H2 = { (x_1,R_H), (x_2,R_H) }

  block matrix:
    M_H2 =
      [ M_11  M_12 ]
      [ M_21  M_22 ]

  diagonal blocks:
    M_11 = self-closure of H at x_1
    M_22 = self-closure of H at x_2

  off-diagonal blocks:
    M_12 = R_H(x_1)^* K_hat(x_1,x_2) P_12 R_H(x_2)
    M_21 = conjugate reverse block

  first implementation:
    P_12 = identity
    same-frame diagnostic only; full U(2) comparison is not yet applied

  readout:
    R_H2 = R_1 + R_2 + 2 K_hat sqrt(R_1 R_2)

H2+ shared electron diagnostic:
  two proton source nodes and one electron entry:
    X_H2+ = { (x_1,S_p), (x_2,S_p), e_(0,0) }

  block matrix:
    M_H2+ =
      [ S_11  S_12  B_1e ]
      [ S_21  S_22  B_2e ]
      [ B_e1  B_e2  H_e  ]

  same-frame source/source bridge:
    K_hat(1,2) = normalized compact-dual pair kernel

  one shared electron:
    n=0, k=0, s=1, Lambda=3, Omega=alpha_*/3

  two-center response:
    K_pair = K_1 + K_2 + 2 K_hat sqrt(K_1 K_2)
    c = (1,1)/sqrt(2)
    K_shared = (1/2) K_pair

  readout:
    R_A(H2+) = Omega K_shared
    R_Tk(H2+) = |(s - Omega) K_shared|

carbon (Schur) packet:
  source:
    compact source charge Z = 6

  occupied entries:
    1s^2: (n,k)=(0,0), s=1, Lambda=3, w_n=1, capacity=2
    2s^2: (n,k)=(1,0), s=2, Lambda=8, w_n=2, capacity=2
    2p^2: (n,k)=(0,1), s=2, Lambda=8, w_n=1, capacity=6

  readout:
    the closed s entries give the scalar core;
    the partial 2p^2 entry gives the non-spherical angular component.
    filled-sea screening Pi(Lambda) is not applied in this viewer yet.

hydrogen (not Schur) diagnostic:
  unreduced packet:
    X_Hraw = (X_p, X_e, R_Q, R_rel)
    proton determinant numerator m_p = +6
    electron numerator m_e = -6
    total external numerator m_H = 0

  readout:
    R_Q(H_raw) = 6 - 6 = 0
    R_A(H_raw) = R_A(p) + R_A(e)
    R_(ATheta)(H_raw) = R_(ATheta)(p) + R_(ATheta)(e)
    R_rep(H_raw) = R_rep(p) R_rep(e)
    R_Tk(H_raw) = norm(R_Tk(p), R_Tk(e), R_Q, R_rel)

```

The display uses normalized response units for comparing row geometry:
`omega = mu = |H_uA| = 1` when that coefficient exists. These are not fitted
particle constants; they are a unit normalization for the dimensionless row
readout.

```text
Theta:
  electron row: E_Theta = Theta
  photon row:   E_Theta = 0

A:
  phi = atan2(y,x)
  oriented A readout:
    R_A = rho^2 sin(n_A phi - tau)

  closure A residual:
    R_A,even = rho^2 [1 - cos(n_A phi - tau)]

  electron row:
    n_A = -1
    E_A = R_A

  photon row:
    n_A = +1
    E_A = R_A

  up quark row:
    Q = +2/3
    determinant-lock numerator m = 4
    E_A = rho^2 sin(4 phi_lock - tau)

  down quark row:
    Q = -1/3
    determinant-lock numerator m = -2
    E_A = rho^2 sin(-2 phi_lock - tau)

  proton packet:
    Q = +1
    determinant-lock numerator m = 6
    E_A = rho^2 sin(6 phi_lock - tau)

  hydrogen atomic packet:
    A panel plots the DRK response term:
      R_A = Omega_(n,k)(Z) K_res Y_k

  hydrogen 2p (Schur):
    A panel plots Omega_(0,1)(1) K_res rho cos(phi - tau)

  H2 coupled packet:
    A panel plots the DRK A response from each H packet,
    coupled by the compact-dual off-diagonal block

  H2+ shared electron:
    A panel plots the single shared electron response over two source nodes:
      R_A = Omega K_shared

  carbon (Schur):
    A panel plots the sum of occupied DRK A response entries

  hydrogen (not Schur):
    A panel plots the unreduced DRK component readout:
      R_A = R_A(p) + R_A(e)
    charge closure is the separate residual R_Q=0

The quark rows do not use naked fractional powers of the base phase. The
charge value is `Q=m/6`; the rendered compact character is the integer
determinant-lock numerator `m` on the sixfold lock cover. Plotting
`sin(Q phi)` directly would be multivalued and creates a branch seam.

The oriented A readout makes conjugate phase rows visually distinct. The even
phase residual is still used inside the positive `u-A` Schur closure term.

A-Theta:
  electron row:
    R_(ATheta) = H_ATheta * Theta * phase-orientation

  photon row:
    H_ATheta = 0 on the decoupled photon row

  hydrogen atomic packet:
    R_source/e = - Omega_(n,k)(Z) K_res

  hydrogen 2p (Schur):
    R_source/e = - Omega_(0,1)(1) K_res rho cos(phi - tau)

  H2 coupled packet:
    R_(ATheta) = R_1 + R_2 + off-diagonal Hermitian block cross term

  H2+ shared electron:
    R_(ATheta) = -Omega K_shared

  carbon (Schur):
    R_source/e = sum over 1s2, 2s2, and partial 2p2 Schur couplings

  hydrogen (not Schur):
    R_(ATheta) = R_(ATheta)(p) + R_(ATheta)(e)

  A-Theta sector:
    R_(A Theta) = H_ATheta * Theta * phase-orientation

Tk:
  photon row:   R_Tk = 0
  electron row: R_Tk = norm(Theta, R_(u|A), R_(ATheta))
  quark rows:   R_Tk = norm(Theta, R_(u|A), R_(ATheta), R_C)
  proton:       R_Tk = norm(R_Tk(u1), R_Tk(u2), R_Tk(d), R_det, R_Q)
  hydrogen:     R_Tk = |(s - Omega_(n,k)(Z)) K_res|
  H2 coupled:   R_Tk = norm(R_Tk(H1), R_Tk(H2), off-diagonal cross residual)
  H2+ shared:   R_Tk = |(s - Omega) K_shared|
  hydrogen 2p:  R_Tk = |(2 - Omega_(0,1)(1)) K_res rho cos(phi - tau)|
  carbon:       R_Tk = norm(R_Tk(1s2), R_Tk(2s2), R_Tk(2p2))
  hydrogen raw: R_Tk = norm(R_Tk(p), R_Tk(e), R_Q, R_rel)

Proton determinant closure:
  R_det = ||c1 wedge c2 wedge c3||^2 - 1
  R_Q   = 4 + 4 - 2 - 6
  In the first implementation, c1=e1, c2=e2, c3=e3, so R_det=0 and R_Q=0.

Carrier:
  quark rows:
    R_C = H_CC (q1^2 + q2^2)
    H_CC = (3/4) C2
    C2(fundamental) = 4/3

Rep:
  compact frame:
    q = (q1, q2)

  Hermitian-square / adjoint readout:
    V2 = 2 q1 q2
    V3 = q1^2 - q2^2

  electron spin-frame readout:
    R_rep(e-) = q1 cos(tau/2) - q2 sin(tau/2)

  photon polarization readout:
    R_rep(gamma) = V3 cos(tau) + V2 sin(tau)

  quark carrier-frame readout:
    R_rep(q_Q) = H_CC (q1^2 + q2^2)
                 [q1 cos(tau/2) + sign(Q) q2 sin(tau/2)]

  proton determinant readout:
    D = c1 wedge c2 wedge c3
    R_rep(p) = D [q1 cos(tau/2) + q2 sin(tau/2)]

  hydrogen atomic filling readout:
    ell = n+k = 0, capacity = 2
    R_rep(H) = (occupancy/capacity) K_res

  H2 coupled readout:
    R_rep(H2) = R_rep(H1) + R_rep(H2)
                + 2 K_hat sqrt(R_rep(H1) R_rep(H2))

  H2+ shared electron readout:
    R_rep(H2+) = (occupancy/capacity) K_shared
    occupancy=1, capacity=2

  hydrogen 2p Schur readout:
    ell = n+k = 1, capacity = 8
    R_rep(2p) = (occupancy/capacity) K_res rho cos(phi - tau)

  carbon Schur readout:
    R_rep(C) = sum_j (occupancy_j/capacity_j) K_res Y_kj
    entries = 1s2, 2s2, 2p2

  hydrogen (not Schur) neutral-pair readout:
    R_rep(H_raw) = R_rep(p) R_rep(e)

  A-Theta sector readout:
    R_rep(ATheta) = Theta [V3 cos(tau) + V2 sin(tau)]
```

## Panels

Each presentation/sector pair is shown as three maps.

```text
left:
  contrast energy E_sigma

middle:
  Tk closure update |delta_Tk| and |R_Tk|

right:
  reciprocal force |-grad_g E_sigma|
```

Contours are equal-energy shells. Vectors are projected force directions.
Each panel carries its own compact scale bar. The color endpoints are the
current displayed response range after the gain setting, in native DRK readout
units:

```text
Theta:    dimensionless contrast
A:        signed phase response
A-Theta:  signed contrast-phase response
Rep:      dimensionless compact-frame response
Tk:       closure-step response units
Force:    selected response per display unit
```

The domain line under the color bar records the current display coordinate:
`chi` for CH2, `psi` for CP2, and the projected spatial chart `X3,X2` for
3+1.

## What This Is Not

This is not yet a particle visualizer, material visualizer, or classical field
simulator. It is the smaller diagnostic layer underneath those views: states,
contrast energy, sector response, and closure update.
