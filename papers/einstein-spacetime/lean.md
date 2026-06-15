# Lean Map: Einstein Spacetime

Planned canonical module:

- `Drk.Papers.EinsteinSpacetime`

Revised upstream dependencies:

- `Drk.Papers.GeneralizedForces`
  - imports `R_Theta`, `G_K(q,u,A,Theta)`, and `barG_K`;
- `Drk.Papers.GravitationalStructure`
  - imports the canonical lift of `RadMet(Theta)`, the DeWitt-type theorem,
    and Einstein trace-weight selection.

First formalization targets:

- `EinsteinSpacetimeImports`
  - package containing the radial-metric canonical sector and branch-background
    coupling imports;
- `NoIndependentSpacetimeCoupling`
  - theorem target stating that spacetime reconstruction cannot introduce a
    new gravitational constant independent of `barG_K`;
- `HypersurfaceDeformationReconstruction`
  - abstract reconstruction theorem from the closure-compatible deformation
    algebra;
- `LorentzianSignatureFromTraceChannel`
  - theorem target tying the unique opposite-sign DeWitt trace channel to the
    normal direction;
- `EinsteinSourceCorrespondenceBarGK`
  - covariant source form with coefficient `8*pi*barG_K/c^4`.
