# Existing simulation and the Smith-chart connection

Located September 18, 2026. This is a source note for the explanatory paper; the existing simulation and manuscript have not been altered by this investigation.

## Existing viewer

The matching simulation is [Compact Dual 3D Slice Viewer](../../bsd-compact-dual/figures/compact_dual_slice_viewer.html), with a static companion generator, `papers/bsd-compact-dual/figures/compact_dual_slices.py`.

The viewer includes CH2, CP2, and overlay modes; coordinate and invariant cuts; affine, Hermitian, metric, and 3+1 presentations; and nine polar, equatorial, and isometric projection panels. The copies under the drk-derived-closure, drk-operator-uniqueness, and fpl-dynamic-closure branches are byte-identical to this FPL copy.

Its default display is a three-real-dimensional coordinate cut, Im(z2)=0, with radial shell curves. This is distinct from the two-real-dimensional, totally geodesic complex-line slice in the new tangent illustration. The visible outer sphere is a display of endpoint/shell data, not an intrinsic spherical model of all CP2. The metric display also uses explicit radial display warps. These distinctions should remain clear if the viewer supplies a paper figure.

In `stereoProject`, polar coordinates are (X/(1-T), Y/(1-T)); equatorial coordinates are (Y/(1-X), T/(1-X)). The third panel is isometric orthographic, despite the strip's collective “Stereographic Projections” heading. On the unit sphere the first two formulas are stereographic charts. The program also applies the same formulas to interior shell data; that use is a display projection and is not automatically a conformal map of a Riemann sphere. No Smith-chart impedance grid or impedance/reflection map is currently implemented.

## Exact Smith construction

Let z = r + i x = Z/Z0 be normalized impedance, with Z0 real and positive. The RF reflection coefficient is

Γ = (z − 1)/(z + 1).

This is a Cayley/Möbius transformation. Since

1 − |Γ|² = 4r / ((r+1)² + x²),

the open passive half-plane r>0 maps to the unit disk. Constant-r and constant-x lines become the familiar Smith-chart circles. An ordinary polar grid projected stereographically does not by itself specify that impedance grid.

The sphere construction can be made explicit using the same polar convention as the viewer. Lift z to the unit Riemann sphere:

X = 2r/(1+|z|²), Y = 2x/(1+|z|²), T = (|z|²−1)/(1+|z|²).

Rotate the sphere through a quarter-turn about its Y axis: (X,Y,T) → (T,Y,−X). Polar stereographic projection then gives

(T + iY)/(1+X) = (z−1)/(z+1) = Γ.

Thus the Smith map has an exact realization as a sphere rotation between stereographic coordinate readings. With z defined by the viewer's polar chart, its current equatorial chart instead gives i/Γ, away from poles. A corresponding reorientation/choice of pole and the correct curve families are needed for the standard Smith presentation. These identities were checked symbolically during this investigation.

## Use in the explanatory note

A useful figure sequence would show the selected CP1 sphere, a CH1 disk with its hyperbolic metric, and the Smith impedance grid under the explicit Möbius map. This would connect an experimental-physics tool to complex projective geometry without identifying the spherical and hyperbolic metrics. The same complex disk can carry either the restricted spherical metric or the hyperbolic metric; their agreement as coordinate domains is not an equality of distances or curvature.

References:

- [Ohio State, Reflection Coefficient and Impedance; Smith-chart circle derivation](https://ximera.osu.edu/em/electromagnetics/smithChart/digInSmithChartDerivationImpedanceAdmittance).
- [Müller, Dascalu, Soto and Boria, The 3D Smith Chart and Its Practical Applications (2012)](https://www.microwavejournal.com/articles/17867-the-3d-smith-chart-and-its-practical-applications), including the sphere/impedance/reflection projection relationship.
