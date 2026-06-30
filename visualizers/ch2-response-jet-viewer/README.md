# Compact-Dual Response Jet Viewer

This visualizer is a stripped-down response-jet viewer. It replaces the material
and particle-specific display with the primitive response object:

```text
state p
sector sigma
contrast energy E_sigma(p)
response jet J_Tk(p) = { E, dE, Hess(E), R_Tk }
```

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
proton, and photon.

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

  A-Theta sector:
    R_(A Theta) = H_ATheta * Theta * phase-orientation

Tk:
  photon row:   R_Tk = 0
  electron row: R_Tk = norm(Theta, R_(u|A), R_(ATheta))
  quark rows:   R_Tk = norm(Theta, R_(u|A), R_(ATheta), R_C)
  proton:       R_Tk = norm(R_Tk(u1), R_Tk(u2), R_Tk(d), R_det, R_Q)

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
