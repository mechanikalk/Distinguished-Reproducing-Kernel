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
  x,y are spatial adjacency coordinates in the selected display plane
  E_sigma(x,y) is a projected compact-dual contrast readout
```

## Sectors

The first version includes four sector readouts.

```text
Theta:
  E_Theta = Theta

A:
  phi = atan2(y,x)
  E_A = Theta + 0.72 rho^2 (1 + cos(2 phi - tau))/2

Theta/A:
  I_cross = 2xy
  E_mix = Theta + 0.55 Theta I_cross
          + 0.18 sin(tau)(x^2 - y^2)

Tk:
  rho_*^2 = 0.34 + 0.18 sin(tau)
  E_Tk = Theta + 1.25 (rho^2 - rho_*^2)^2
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

## What This Is Not

This is not yet a particle visualizer, material visualizer, or classical field
simulator. It is the smaller diagnostic layer underneath those views: states,
contrast energy, sector response, and closure update.
