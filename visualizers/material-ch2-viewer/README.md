# Material Compact-Dual Transform Viewer

This folder contains a standalone browser visualizer for finite material packets. It is intentionally
separate from paper-specific figure folders.

## Current Targets

The first implemented particle targets are the single electron row, its positron conjugate, a
neutral null-pair row, a neutral theta scalar row, and the six quark color rows. They are
intentionally simpler than a material packet:

```text
CP2 compact point -> charged, neutral, or color compact-dual row
row data          -> carrier singlet or rank-three carrier, Q=+/-1, Q=+2/3, or Q=0
CH2 requirements  -> theta depth channel + A phase/winding channel
R3/3+1 readout    -> density, circulation, or scalar/time support
```

These targets do not use a crystal lattice and do not multiply when the cell slider changes. They
are the first rung for checking the CP2-to-CH2 translation before adding nuclei, screening, or
materials. The positron row uses the same density packet as the electron row, but reverses the
stabilizer phase/winding sign. The null-pair row has no localized charged density packet; it renders
paired counter-running `A` support with only faint theta support. The theta row has no `A` winding
and no charged density packet; it renders scalar/depth support. Their CH2 panels are rendered as
invariant mode nets: equal-depth CH2 shells, compact-dual mode loops, and phase/winding or depth
threads colored by the selected downstream readout. This follows the same visual grammar as the
compact-dual geometry viewer and avoids treating the row as a raw point cloud or a flat slice.

The quark rows are rank-three color carrier control rows, not protons and not isolated final particle
claims. Each row assigns one finite CP2 point a fractional stabilizer winding and a three-branch
color support. The implemented family is:

```text
u, c, t : Q=+2/3
d, s, b : Q=-1/3
```

The CH2 readout renders fractional `A` closure requirements as three locked color branches. The
`e-` layer is intentionally absent for these rows because they are not lepton-density packets.

The `2-up` window toggle displays two synchronized view windows. The material selector edits only the
selected window (`Left` or `Right`); all other controls apply to both windows at once. This is meant
for electron/positron comparison: put `e-` in one window and `e+` in the other, then compare `A` or
`A+e-`. The density geometry should match while the phase/current orientation reverses.
For the null pair, compare against `e-` or `e+`: the charged row should keep a localized density
core, while the null-pair row should keep paired transverse circulation and no `e-` density packet.
For the theta row, compare against the null pair: theta should localize as scalar/depth support,
while the null pair should remain paired circulation.
For the quark row, compare against `e-` or the null pair: the quark row should keep three locked
color branches and fractional `A` winding, while the charged lepton keeps a single localized density
packet and the null pair keeps paired transverse circulation.

The material target is a finite `N x N x N` NaCl rock-salt packet. The atom positions
are first lifted to CP2 compact points. The periodic-table CH2 filling law and the rock-salt basis
then assign an electrical shell packet to each CP2 point. Each finite CP2 point generates a family
of wave-like CH2 closure requirements. The CH2 side visualizes a finite truncation of those induced
requirements.

The initial transform is:

```text
atom packet         -> CP2 compact points
periodic table      -> CH2 shell modes (n,k), s=n+k+1, Lambda=s(s+2)
filling energy      -> E(n,k,Z)=s-alpha*Z(n+1)/[s(s+2)]
site assignment     -> CP2 node carries occupied shell packet Omega_shell
mode fan-out        -> each CP2 node generates CH2 closure requirements C_beta
finite preview      -> sampled requirements C_(h,k,l)
```

The implemented shell law is the one used by
`papers/periodic-table-compact-dual/regenerate_tables.py`:

```text
s(n,k)       = n+k+1
Lambda(n,k)  = s(n,k)(s(n,k)+2)
ell(n,k)     = n+k
cap(k)       = 2(2k+1)
E(n,k,Z)     = s(n,k) - alpha* Z (n+1)/Lambda(n,k)
alpha*       = 0.78
```

For the current NaCl preset, the structural ions are assigned by their electrical shell:

```text
Na+ : Z=11, electron count 10, closed Ne-like shell
Cl- : Z=17, electron count 18, closed Ar-like shell
```

Each CP2 point therefore carries the occupied `(n,k)` shell packet of its ion. The CH2 preview is a
finite field-like truncation of the closure requirements induced by those shell-assigned CP2 points:

```text
CP2 site a       -> (xi_a, Omega_a)
CH2 requirement -> C_beta(a) = P_{beta,a} Omega_a
packet          -> C_beta = sum_a C_beta(a)
```

The current code still samples `beta` by integer `(h,k,l)` mode directions, so this is a preview of
the fan-out, not yet the final compact-dual pairing operator `P_{beta,a}`. Visually, the CH2 panel
renders the sampled requirement packet as wave-like field sheets rather than points. It is not a
continuum Green function and it is not a user-selected property transform.

## Projected Property Readout

Once the CH2 closure-requirement packet is available, properties should be sampled from that packet
and then projected back to a visible presentation. The property is therefore downstream of closure,
not an input channel selected before the transform.

The intended pipeline is:

```text
CP2 shell-assigned finite packet  ->  CH2 closure requirements C_beta
CH2 property projector M_j        ->  projected property coefficients R_j(beta)
backprojection                    ->  CP2 slices or 3D atom-position presentation
```

In formula form:

```text
C_beta       = sum_a P_{beta,a} Omega_a
R_j(beta)    = M_j(beta) C_beta
Property_j(a)= sum_beta P^*_{beta,a} R_j(beta)
```

where `j` can represent a readout such as spin density, conduction channel strength, optical
transition weight, band-edge contribution, or closure-gap participation. These readouts should be
displayed either on the ordinary 3D crystal packet or on selected CP2 slices.

For a static ionic crystal, the first two CH2 readouts are:

```text
theta : closure-depth / contrast requirement induced by the occupied shell packet
A     : phase/winding requirement, active for charged particle rows
alpha : static susceptibility / polarizability response on the same closure requirements
e-    : electron occupancy requirement from the occupied shell packet
```

The viewer therefore renders the CH2 requirement packet as a wave-like field with selectable
downstream readouts `theta`, `A`, `alpha`, `e-`, an `A+e-` composite, or combined `theta+A+alpha`. These readouts are not inputs
to the CP2 assignment; they are projections of the closure-requirement packet after the shell
assignment.

The `A+e-` view is a layered composite: phase/winding paths are evaluated and colored by `A`, while
electron-density lobes are evaluated and colored by `e-`. It is not a scalar blend of the two fields.

The first inverse readout implemented is the electron distribution in the ordinary 3D crystal
presentation. It is computed by a finite adjoint mode sum:

```text
psi_e(x)  = sum_beta sqrt(C_beta^e) exp(i(<beta,x> + phi_beta^e))
rho_e(x)  = |psi_e(x)|^2
```

This is a sampled inverse projection of the CH2 electron requirement channel back to R3. It is not
yet the final `P^*_{beta,a}` operator, but it keeps the direction correct: CP2 shell assignment first,
CH2 closure requirements second, R3 property readout third. For rendered modes, the phase
`phi_beta^e` is computed from the full finite CP2 packet, not just the center basis cell. The inverse
readout intentionally uses a closure-shell-diverse set of finite modes rather than only the globally
strongest low modes; otherwise the picture collapses into a one-cell-looking low-mode
reconstruction.

## CH2 Projection Geometry

The CH2 panel is a bounded ball projection of a negatively curved space. It is not a rectilinear
flat-space rendering. The current display samples radial closure depth `R` and maps it to the visible
ball coordinate by

```text
rho = tanh(R).
```

Equal increments of `R` therefore crowd toward the visible boundary. That crowding is the projection
compression of negative curvature, not a claim that CH2 itself has a flat rectangular metric. The
finite material field sheets are drawn along radial geodesic rays and equal-depth shells in this
ball projection. The single electron uses the same radial-depth projection but renders the
requirements as an invariant mode net rather than planar field sheets.

The `Scaffold` display toggle hides the CH2 boundary and equal-depth geometric loops in the
single-electron CH2 panel, leaving only the electron winding/depth paths and core marker. The `Auto`
toggle starts a cinematic camera pass through several symmetry views and suppresses canvas labels and
axes while it is active.

The `Shells` slider controls the number of electron-density radii used by the `e-` layer in the
single-electron CH2 render. Increasing it adds more density lobes without changing the CH2 depth
window. The `A` and `theta` layers use a fixed reference set of radii so their phase/depth geometry
does not change when the density-shell count changes.

The `Window` slider controls the maximum evaluated CH2 depth before the bounded display projection:

```text
0 <= R <= R_window,       0.75 <= R_window <= 80.00,       rho = tanh(R).
```

Increasing the window extends the requirement paths deeper into CH2; because the display is bounded,
large depths crowd toward the visible boundary. The renderer adapts its path sampling as this window
grows, and scaffold shells are spaced in the visible bounded coordinate up to `tanh(R_window)` so
large windows do not collapse into a few coarse boundary arcs.

The `Slice` selector chooses the displayed real 3-plane inside the four real coordinates
`(Re z1, Im z1, Re z2, Im z2)`. The default is `Im z2 = 0`, so the visible coordinates are
`(Re z1, Im z1, Re z2)`. Other coordinate slices set one of the four real coordinates to zero and
evaluate the CH2 radius and electron phase after lifting the visible point into that selected
four-coordinate chart.

## CP2 Electron Reading

The CP2 electron panel is not a transported copy of the CH2 paths. It is the compact reading of the
same row through the DRK denominator on the selected slice:

```text
D_+(z) = 1 + <z,z>,        K_+(z,z) = D_+(z)^(-3).
```

The compact electron packet is drawn from this finite kernel weight, with the charge phase rendered
as a compact fiber. Thus CH2 shows the noncompact requirement field, while CP2 shows the finite
compact kernel packet/fiber of the same electron row.

## 3+1 Electron Readout

The `3+1` view maps the selected compact-dual point into the Hermitian spacetime readout. For
`z=(z1,z2)` with `z1=x+iy` and `z2=u+iv`, the displayed spatial vector is

```text
X = 2 Re(z1 conj(z2)) = 2(xu + yv)
Y = 2 Im(z1 conj(z2)) = 2(yu - xv)
Z = |z1|^2 - |z2|^2 = x^2 + y^2 - u^2 - v^2.
```

The scalar/time readout is the same compact DRK kernel weight

```text
T ~ K_+(z,z) = (1 + <z,z>)^(-3).
```

Because no single spatial direction is intrinsic to the compact-dual row, the single-electron `3+1`
panel does not render only one selected Hermitian chart. It first computes the Hermitian spatial
vector `V(z)=(X,Y,Z)` and then displays the six reflected face readings over `+X`, `-X`, `+Y`,
`-Y`, `+Z`, and `-Z`. The scalar/time weight `K_+(z,z)` is shared by all six readings. Thus the CP2
closed phase fiber becomes a circulating current/spin-frame structure in the `3+1` presentation,
while the `e-` layer becomes a localized compact density/current support without privileging one
spatial chart direction.

## Finite Packet Size

The cell count `N` should not change the underlying rock-salt symmetry, but it should change the
finite compact-dual packet being paired against CH2. The transform used here is a finite character
pairing on that compact-dual packet. The viewer first uses a cheap finite packet factor to rank
candidate CH2 modes, then recomputes the rendered modes from the actual finite CP2 packet:

```text
C_beta^j =
  | N^{-3} sum_{cell a} sum_{basis b}
      m_j(b) w_CP(a,b) chi_beta(a,b)
  |^2.
```

Here `p_CP(a,b)` is the compact-dual lift of the actual finite material point and `w_CP(a,b)` is its
Fubini-Study weight. The character `chi_beta` is evaluated on the finite packet coordinate of each
point. The finite packet factor is only the candidate search approximation; the rows used by the CH2
field and the inverse R3 readout are corrected by the full finite CP2 sum.
The inverse electron-density readout uses the full finite-packet phase, so it accounts for the full
`N x N x N` crystal packet rather than only the center conventional cell.

The scalar mean lobe of the finite packet is projected out before displaying CH2 requirements. That
near-zero component records the packet average; it is not a nontrivial closure mode.

For a cubic finite packet, the first nontrivial character orbit has six coordinate representatives.
The viewer therefore does not draw raw mode rays as physical objects; it renders the closure field
assembled from those representatives.

The visualizer is not yet a first-principles electronic-structure solver. Spin, band gap,
conduction, and optical entries are still material readouts for NaCl used to anchor the interface
while the compact-dual material transform is developed.

## Physics Ledger

Derived or structural in this first pass:

- Rock-salt unit packet basis for the finite material packet.
- CP2 point assignment from atom positions.
- Periodic-table shell assignment at each CP2 point.
- Sampled CH2 closure requirements from the CP2 shell packet.
- Exact finite CP2 packet correction for the visible CH2 modes.
- Field-sheet rendering of sampled requirements in the bounded CH2 ball.
- Closure response through the CH2 filling law and its `Lambda_s=s(s+2)` denominator.

Material presets in this first pass:

- NaCl band gap.
- Refractive index.
- Closed-shell spin classification.
- Insulating/conduction text.

Next mathematical targets:

- Replace material presets with compact-dual mode calculations.
- Add multiple species/material presets without changing the transform.
- Replace the sampled `(h,k,l)` preview with the derived compact-dual pairing `P_{beta,a}`.
- Compute band structure from the resulting CH2 requirement packet rather than only weighted dots.
- Define property projectors `M_j(beta)` for spin, optical response, conduction, and band-edge
  participation.
- Backproject those projected properties to the 3D crystal packet and to CP2 slices.
- Replace the current sampled electron inverse sum with the derived adjoint pairing `P^*_{beta,a}`.

Open the viewer directly:

```text
file:///Users/socrates/projects/physics/fpl/visualizers/material-ch2-viewer/index.html
```
