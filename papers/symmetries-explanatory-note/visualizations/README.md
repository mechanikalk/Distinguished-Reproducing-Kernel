# Compact-dual illustrations

## Preferred view: sphere–plane–hyperboloid with a common projection

`compact-dual-common-projection.html` implements the user's clarified arrangement: the full sphere below, the tangent plane through the shared point, and the upper hyperboloid above. `riemann-sphere-projection.html` is kept in sync with this version. The author-selected screenshot is now included as Figure 1 in the manuscript's geometry section.

The inline renderer reads the copy at `/Users/socrates/.codex/visualizations/2026/09/17/01a0b052-7ab1-79c3-816f-f0f92ac963d1/riemann-sphere-projection.html`. The FPL source paths are outside the conversation's visualization read roots, so final inline references must use the thread copy.

The interactive view has a **White background** switch (off gives black) with matching line and label palettes, plus an **Algebra lines** slider from 0 to 117. The slider progressively adds curves across both parameter families while retaining the curves already shown. Projection coordinate and view elevation remain adjustable. The default view is black with all curves shown. These controls affect the interactive view. The manuscript uses the author's chosen screenshot; earlier vector exports retain their original settings.

### Riemann zeta image in the tangent plane

Following the user's supplied reference, the tangent plane contains an actual numerical zeta-image grid. The subsequent presentation request removes the Riemann/zeta labels and labels the plane "Shared Lie algebra." The curves remain images of input lines with fixed Re(s) or fixed Im(s), using w=0.22 ζ(s) in the shared complex chart. The fixed scale is a display choice, not a geometric normalization or a derived coupling. Ambient plane coordinates remain (2 Re w,2 Im w,0).

The two curve families are numerical images of a rectangular complex-coordinate grid, not hand-drawn circles. `generate_zeta_plane_data.py` evaluates ζ with mpmath at 20 decimal digits, checks ζ(2)=π²/6, ζ(0)=−1/2, ζ(−2)=0 and complex-conjugation symmetry, and embeds the data without external requests. `zeta-plane-data.json` records 117 curves, the enlarged domain −6≤Re(s)≤8 and −12≤Im(s)≤12, and the initial sample step 0.025. Midpoint refinement controls curvature near the pole to a chord-error threshold of 0.001 in function-output coordinates, up to depth nine. The sampled polylines are then simplified with tolerance 0.0015. Output coordinates are rounded to six decimals. Samples near the pole at s=1 or far outside the display are broken; finite segments are clipped to the plane rectangle before camera projection. The visible plane now extends to ±2.8 in ambient coordinates, and the plotted pattern uses a larger chart scale than the earlier version.

This displays ζ(s) explicitly. Placing its image in the tangent chart does not establish that the compact-dual geometry canonically selects or generates ζ. That remains the proposed interpretation of the overlay. The independent shared-projection controls continue to demonstrate the sphere/hyperboloid mapping.

### Manuscript exports

White-background versions are in `../figures/shared-lie-algebra-white.pdf` (vector), `.svg` (vector) and `.png` (400 dpi). `../figures/build_shared_lie_algebra_figure.py` rebuilds all three from the same geometry and function data as the interactive view. These earlier exports remain separate from the author's selected screenshot, `../figures/compact-dual-lower-dimensional-analogue.png`. The manuscript now includes that screenshot through `../figures/shared-lie-algebra-caption.tex`, which explains the lower-dimensional CH1/CP1 analogy, shared tangent frame, projection, metric conventions, and illustrative planar overlay.

The visible label "Shared Lie algebra" is shorthand for tangent directions in the common complexified setting sl3(C). The selected plane is a complex-line tangent slice under Cartan duality, not itself the full algebra or a bracket-closed subalgebra. The manuscript caption makes the meaning precise. Visible function labels and the rim-continuation annotation have been removed as requested.

The sphere represents a totally geodesic CP1 slice of CP2, and the hyperboloid represents the corresponding CH1 slice of CH2. This is one complex direction in the full tangent space C2, not a three-dimensional embedding of either full space. The displayed frame is e1=(1,0,0), e2=(0,1,0)=J e1, a real orthonormal basis of the selected tangent plane.

### Exact drawing and projection

Use ambient coordinates (X,Y,Z). The two quadrics are

- Sphere: X²+Y²+(Z+1)²=1.
- Upper hyperboloid: (Z+1)²−X²−Y²=1, Z≥0.

They meet at p=(0,0,0), and both tangent planes there are Z=0. The sphere has center (0,0,−1) and radius one. Its opposite pole S=(0,0,−2) serves as the projection center for both quadrics. The selected hyperboloid sheet is cropped at finite radius in the drawing and continues without a boundary.

For w=x+iy, set u=|w|². The plane point and two surface points are

P(w) = (2x,2y,0),

Q+(w) = (2x/(1+u), 2y/(1+u), −2u/(1+u)),

Q−(w) = (2x/(1−u), 2y/(1−u), 2u/(1−u)), u<1.

These obey Q± = S+(P−S)/(1±u). Therefore S, Q+, P, Q− lie on the same ray, in that order for 0<u<1. The projection coordinate is w=(X+iY)/(Z+2). The square marks P, and colored circles mark Q+ and Q−. The plane uses twice the real and imaginary coordinates of w so that its tangent metric is 4|dw|².

The image of the sphere minus S is the whole complex plane. The image of the upper hyperboloid is its open unit disk. Adding a point at infinity to the plane gives the Riemann sphere CP1. Thus the common target is a complex coordinate plane; the two images are not equal, and the hyperboloid does not become a second compact sphere. The visualization draws the hyperboloid as a surface, rather than replacing it by its disk image.

### Metrics and interpretation

The sphere uses the Euclidean ambient metric dX²+dY²+dZ². The hyperboloid uses the Minkowski ambient form dX²+dY²−dZ², which restricts to a positive-definite hyperbolic metric. Its visible bowl must not be interpreted using the Euclidean induced metric. At p both ambient forms restrict to dX²+dY² on the shared tangent frame. In the projection coordinate their metrics are

- Compact: ds² = 4|dw|²/(1+|w|²)².
- Noncompact: ds² = 4|dw|²/(1−|w|²)², |w|<1.

They agree at w=0 and have constant Gaussian curvatures +1 and −1. Common projection coordinates do not make these metrics isometric. This is a coordinate illustration of the tangent identification in the chosen complex-line slices; it does not supply a global pointwise identification of CH2 with CP2. The model's ambient Minkowski form is not the physical Lorentzian construction in the manuscript.

Suggested caption: *Sphere, shared tangent frame, and hyperboloid in one complex direction of the CH2/CP2 compact dual. The compact CP1 slice is represented by a Riemann sphere below the plane; the noncompact CH1 slice by an upper hyperboloid above it. They touch at p with the same tangent frame. A ray from S projects points of both surfaces to a shared complex coordinate w. The sphere uses the Euclidean induced metric and the hyperboloid the Minkowski induced metric; their curvatures are +1 and −1.*

References: [Haydon, The Riemann sphere and stereographic projection](https://people.maths.ox.ac.uk/haydon/a2/riemann.pdf); [Parker, Notes on Complex Hyperbolic Geometry](https://www.maths.dur.ac.uk/users/j.r.parker/img/NCHG.pdf), complex geodesics; the manuscript's signed Kähler metric. The formulas above specify the translated quadrics and the common projection convention independently of the drawing.

## Earlier tangent-space illustration

`compact-dual-tangent-slices.html` is an interactive explanatory fragment. It has not been inserted into the manuscript as a figure.

## Meaning

At corresponding basepoints, the full tangent spaces of CH2 and CP2 are Hermitian spaces of complex dimension two (four real dimensions). Their Cartan-duality identification is represented algebraically by p → i p. Choosing one complex line in these identified spaces gives paired totally geodesic CH1 and CP1 slices. In the paper's curvature normalization, these have constant Gaussian curvatures −1 and +1. CP1 is a round two-sphere; CH1 is a real hyperbolic plane.

The visualization superposes the standard spherical and upper-sheet hyperboloid coordinate models. With geodesic distance r and angular coordinate θ, their points are:

- Compact: (sin r cos θ, sin r sin θ, cos r).
- Noncompact: (sinh r cos θ, sinh r sin θ, cosh r).
- Common tangent plane: (r cos θ, r sin θ, 1).

Both surfaces meet at p = (0,0,1) and have tangent plane z = 1 there. The display subtracts 1 from the height coordinate only to center the view. It plots patches with 0 ≤ r ≤ 1.2, not the entire sphere or hyperboloid. At r = 0, both radial derivatives are (cos θ, sin θ, 0).

The sphere uses the Euclidean ambient metric dx² + dy² + dz². The hyperboloid uses dx² + dy² − dz²; this restricts to a positive-definite metric on the hyperboloid. Its appearance as a bowl in the coordinate display must not be read using the Euclidean induced metric. The two induced metrics in polar coordinates are dr² + sin²(r)dθ² and dr² + sinh²(r)dθ², respectively. The Minkowski ambient space of this model is not the physical Lorentzian construction in Section 9.

On a projective chart, set z2 = 0 in the signed Kähler metric from Section 3. The restricted metric is 4|dz1|²/(1 ± |z1|²)². Radial distance is r = 2 arctan|z1| on CP1 and r = 2 artanh|z1| on CH1. These give precisely the sphere and hyperbolic-plane metrics above. Thus the picture is an exact model of selected complex-line slices, and an illustration of the tangent identification; neither full four-real-dimensional space is an ordinary two-surface in three-space.

Sources: the paper's signed metric and Cartan-duality construction; Parker, *Notes on Complex Hyperbolic Geometry*, complex geodesics; ETH *Symmetric Spaces* lecture notes, Section 2.9.4 (duality). The explicit embedding and induced-metric formulas above specify the visualization independently of the drawing.
