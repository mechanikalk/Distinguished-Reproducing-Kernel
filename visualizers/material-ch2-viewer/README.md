# Material Compact-Dual Transform Viewer

This folder contains a standalone browser visualizer for finite material packets. It is intentionally
separate from paper-specific figure folders.

## Current Targets

The first implemented particle target is a single electron row. It is intentionally simpler than a
material packet:

```text
CP2 compact point -> electron compact-dual row
row data          -> carrier singlet, Q=-1, spin j=1/2
CH2 requirements  -> theta depth channel + A phase/winding channel
R3 readout        -> displayed electron packet density
```

This target does not use a crystal lattice and does not multiply when the cell slider changes. It is
the first rung for checking the CP2-to-CH2 translation before adding nuclei, screening, color, or
materials. Its CH2 panel is rendered as an invariant mode net: equal-depth CH2 shells, compact-dual
mode loops, and phase/winding threads colored by the selected downstream readout. This follows the
same visual grammar as the compact-dual geometry viewer and avoids treating the electron as a raw
point cloud or a flat slice.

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
downstream readouts `theta`, `A`, `alpha`, `e-`, or combined `theta+A+alpha`. These readouts are not inputs
to the CP2 assignment; they are projections of the closure-requirement packet after the shell
assignment.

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
