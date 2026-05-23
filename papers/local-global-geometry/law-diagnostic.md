# Diagnostic Map Of Existing Physical Laws

Companion note to `Local Evolution and Global Consistency: A Descent Theorem
for Geometry`.

## Purpose

The theorem gives a diagnostic for physical laws.  It does not ask first
whether a law is empirically useful.  Many laws are extremely successful
inside their domains.  It asks a sharper question:

> What structure makes the law globally consistent when its local data overlap?

In this note, a "failure" or "defect" does not mean that a law is empirically
false.  It means that the law is incomplete as an intrinsic local-to-global
ontology.  A law is defective in this sense when global consistency is supplied
by something outside the law: a fixed background, a boundary condition, a
measurement rule, a coarse-graining assumption, a constitutive closure, a gauge
quotient, or a deeper geometric object.

The diagnostic therefore separates empirical success from ontological
completion.

## Categories

The categories are not mutually exclusive.  A mature theory can be geometric
in one respect, background-dependent in another, and externally patched at a
measurement or boundary layer.  The labels below mark the main source of the
law's local-to-global consistency.

### A. Descent-native or nearly descent-native laws

These laws already contain substantial local-to-global structure.  They use
fields, bundles, connections, constraints, covariance, local algebras, or other
objects whose local representatives can be restricted and glued.

Their remaining defect is usually not that they lack geometry, but that their
geometry is not fully closed: it may depend on a background, leave parameters
free, require quantization, or fail at singularities.

### B. Background-dependent geometric laws

These laws are geometric, but the geometry is supplied as a stage rather than
derived as the realized consistency structure.  They can be locally consistent
because the background already decides what counts as an overlap, a distance, a
causal relation, or a time evolution.

Their defect is that they borrow the global object instead of explaining it.

### C. Constraint-repaired local laws

These laws give local equations, but consistency requires additional
constraints, gauge choices, conservation equations, boundary data, or
admissibility rules.  The local update rule alone is not the whole law.

Their defect is that the patching structure is doing essential work but is not
always treated as ontological.

### D. Effective or coarse-grained laws

These laws are powerful descriptions at a macroscopic, statistical, continuum,
or symmetry-reduced level.  They succeed by suppressing microscopic detail and
using averaged state variables.

Their defect is that their local variables are not exact local ontology.  The
gluing works only relative to a regime, scale, closure relation, or ensemble
assumption.

### E. Epistemic, readout, or interpretation-dependent laws

These laws or postulates connect formal state evolution to observed outcomes.
They may be predictively indispensable, but they do not by themselves provide
an intrinsic local-to-global realization.

Their defect is that they require a separate account of what is real, what is
measured, and why the readout rule is globally compatible with the rest of the
theory.

## Fifteen-law diagnostic

| # | Law or framework | Category | Where it succeeds | Descent defect exposed by the theorem | What would repair or complete it |
| --- | --- | --- | --- | --- | --- |
| 1 | Newton's laws of motion | B/C | Gives deterministic local evolution for particles once forces and initial data are specified. | The law presupposes absolute time, a global configuration space, and externally specified forces. Pointwise particle updates do not by themselves define overlap agreement or global consistency. | A common configuration geometry, force law, constraint structure, and background time. In modern terms, Newtonian mechanics is completed by geometric mechanics on phase space. |
| 2 | Newtonian gravitation | B/C | Excellent weak-field, slow-motion approximation; gives a simple global force law and a potential theory. | Gravity is instantaneous and depends on a global mass distribution. The Poisson equation is an elliptic global constraint, not local evolution alone. Boundary conditions and absolute space are external. | A field geometry that explains gravitational compatibility locally. General relativity is the standard geometric repair. |
| 3 | Lagrangian and Hamiltonian mechanics | A/B | Encodes evolution through an action, symplectic form, constraints, and variational structure. It is much closer to descent than point-force mechanics. | The configuration space, action, admissible variations, constraints, and boundary terms are chosen externally. Gauge systems require quotienting or constraint reduction. | Treat the action, phase space, constraints, and symmetries as the common geometric object rather than a mere calculation method. |
| 4 | Conservation laws and Noether laws | A/C | Explain local-to-global conservation through continuity equations and symmetry. They are one of the clearest examples of compatibility across regions. | Conservation laws are not complete evolution laws. They depend on an underlying action, symmetry, stress tensor, current, and boundary flux structure. | Embed conservation inside a full descent geometry where currents, symmetries, and boundary terms are restrictions of one object. |
| 5 | Thermodynamics | D | Gives robust macroscopic laws for heat, work, entropy, equilibrium, and irreversibility. | Thermodynamic state variables are coarse-grained. Equilibrium, reservoirs, equations of state, and the arrow of time are not derived from local thermodynamic evolution alone. | A microscopic or deeper geometric/statistical structure that explains why thermodynamic variables glue and why entropy behaves irreversibly in the relevant regime. |
| 6 | Statistical mechanics and the Boltzmann equation | D/E | Connects microscopic dynamics to macroscopic probabilities and transport; explains many thermodynamic regularities. | It depends on ensemble interpretation, coarse-graining, molecular chaos, typicality, and a probability measure. The distribution is not automatically an ontological local field. | A theory in which the probability structure either is ontological or is derived from a deeper descent geometry of states, histories, or correlations. |
| 7 | Navier-Stokes and continuum fluid mechanics | D/C | Extremely successful continuum law for fluids; gives local PDE evolution for velocity, density, pressure, and stress. | It requires constitutive relations, continuum assumptions, boundary/interface conditions, and sometimes turbulence closures. Local PDE data alone do not guarantee global smoothness or physical continuation. | A kinetic or microscopic geometry plus a controlled continuum limit and intrinsic boundary/interface gluing rules. |
| 8 | Maxwell's equations | A/B | A highly geometric field law. In differential-form language, it naturally encodes local restriction, charge conservation, gauge potential, and wave propagation. | The usual formulation presupposes spacetime geometry, a metric/Hodge star, charge-current sources, and global bundle/topology data. Gauge potentials reveal that global sectors are not captured by local field strengths alone. | Treat electromagnetism as connection geometry over spacetime, with charges, topology, and gauge equivalence included in the descent object. |
| 9 | Special relativity | B | Supplies a common causal and metric geometry for local laws; resolves consistency of inertial frames through Lorentz structure. | Minkowski spacetime is fixed rather than explained. Special relativity supplies the stage for gluing but not the dynamics of the stage or the matter laws placed on it. | A dynamical or deeper geometry that explains why this causal structure is realized. General relativity is the classical repair, but not a final quantum one. |
| 10 | General relativity and the Einstein field equations | A | The strongest classical example of ontology-as-geometry. Local physics, causal structure, and gravitational dynamics are tied to one metric field. | Initial-value constraints, singularities, global topology, boundary/asymptotic choices, and coupling to quantum matter remain unresolved. The theory is geometric, but not fully closed as a final local-to-global law. | A quantum-compatible descent geometry that keeps the successful local covariance and constraint structure while removing singular/external choices. |
| 11 | Friedmann equations and standard cosmology | D/B | Gives a powerful symmetry-reduced description of cosmic expansion and large-scale observations. | It assumes homogeneity, isotropy, matter components, dark sector parameters, and initial conditions. It is a reduced model of a global geometry, not an intrinsic derivation of that geometry. | A law that derives the cosmological geometry, matter content, and parameters from a deeper consistency structure rather than fitting them as external data. |
| 12 | The Schrodinger equation | B/E | Gives exact-looking unitary evolution in many domains and captures interference, phase, and superposition. | For many-body systems the state lives on configuration space rather than ordinary local physical space. Measurement and subsystem readout are not intrinsic to the equation. Local subsystem states are generally not faithful to the global state. | Either the Schrodinger state/evolution structure is ontological, or it is an effective representation of a deeper descent geometry that carries the actual gluing. |
| 13 | Born rule and projection/measurement postulate | E | Correctly connects quantum formalism to observed frequencies and laboratory outcomes. | It is not a local evolution law. Projection depends on measurement context and introduces a readout/update rule not derived from unitary evolution alone. It externally patches formal state evolution to outcomes. | A measurement theory in which outcomes, probabilities, and reductions arise from the same global consistency structure as the dynamics. |
| 14 | Dirac equation and relativistic spinor dynamics | A/B | Geometrizes spin, relativistic covariance, antimatter structure, and coupling to gauge fields. | The single-particle equation is not stable as a final interacting theory. It presupposes spin structure, background spacetime, and gauge fields; full consistency requires quantum field theory. | Spinor bundle and gauge-connection geometry embedded in a full local quantum field/descent framework. |
| 15 | Quantum field theory and the Standard Model gauge laws | A/B/C | The most sophisticated existing local law structure: gauge bundles, local fields, renormalization, locality, symmetry, anomaly-cancellation conditions, and particle interactions. | It still depends on background spacetime in ordinary formulations, has many free parameters, uses renormalization/effective limits, leaves measurement ontology unsettled, and does not include quantum gravity. Nonperturbative global sectors can be subtle. | A background-independent exact descent geometry in which gauge structure, matter content, parameters, measurement, and gravity are all restrictions of one realized object. |

## Compression by defect type

### Background dependence

Newtonian mechanics, Newtonian gravity, Maxwell theory in its usual form,
special relativity, Dirac theory, and ordinary quantum field theory all borrow
part of their global consistency from a pre-given arena.  The law may be
geometric, but the geometry is not fully explained by the law.

### External constraints and boundary data

Hamiltonian mechanics, gauge theory, Maxwell theory, general relativity,
fluid mechanics, and cosmology require constraints, admissibility conditions,
boundary choices, gauge quotients, or global topology.  The theorem says these
are not secondary bookkeeping details when they determine which local data can
belong to one world.

### Coarse-graining and effective variables

Thermodynamics, statistical mechanics, Navier-Stokes, and standard cosmology
are not exact local ontologies.  Their state variables work because a regime
or averaging procedure has already selected what counts as a consistent local
description.

### Measurement and readout

The Schrodinger equation plus the Born/projection rules exposes the sharpest
quantum version of the diagnostic.  If the formal state supplies exact global
consistency, it cannot be merely epistemic.  If it is not ontological, then it
is not the final exact law; some deeper structure must be doing the gluing.

### Free parameters

Newtonian constants, thermodynamic coefficients, Standard Model masses and
couplings, cosmological parameters, constitutive fluid coefficients, and
renormalized effective constants all mark places where the law does not close
itself.  A parameter can be empirically fixed and still signal that the law is
not an intrinsic final geometry.

## Ranking by closeness to the paper's criterion

### Closest existing laws

1. General relativity.
2. Gauge theory and the Standard Model local structure.
3. Maxwell theory in bundle/connection form.
4. Dirac/spinor geometry.
5. Noether/conservation structure.

These already show that successful exact-looking laws become geometric when
their consistency conditions are made explicit.

### Successful but background-borrowing laws

1. Special relativity.
2. Lagrangian and Hamiltonian mechanics.
3. Newtonian gravitation.
4. Ordinary quantum field theory on fixed spacetime.
5. The Schrodinger equation in fixed configuration space.

These have strong mathematical structure, but the common arena or state space
is taken as given.

### Clearly effective laws

1. Thermodynamics.
2. Statistical mechanics/Boltzmann theory.
3. Navier-Stokes.
4. Friedmann cosmology.

These are not failures in practice.  They are failures only as final ontology.
Their local variables are regime-dependent.

### Most externally patched laws or postulates

1. Born rule/projection.
2. Measurement postulates generally.
3. Constitutive closures in continuum mechanics.
4. Gauge fixing and quotient choices when treated as afterthoughts.
5. Boundary/asymptotic choices that determine global sectors.

These are the clearest places where a law is not merely evolving local data.
It is also importing a rule for which local descriptions count as one realized
world.

## Main lesson

The diagnostic does not show that existing laws are useless.  It shows why
they are not all the same kind of success.

Some laws are successful because they are already geometric.  Some are
successful because they borrow a background geometry.  Some are successful
because they work only after constraints, gauges, boundary data, or
coarse-graining are supplied.  Some are successful as readout rules but are not
evolution laws at all.

The local-global theorem turns these differences into a test:

> Find the object that performs restriction, overlap comparison, gluing, and
> unique continuation.  That object is the real geometry of the law.

If that object is inside the law, the law is ontologically geometric.  If that
object is outside the law, the law is effective, patched, or incomplete.  If no
such object exists, the law cannot guarantee global consistency.

This is the branch worth developing: a descent diagnostic for physical laws.
It would not merely list problems with existing theories.  It would identify
exactly where each theory hides, borrows, or fails to supply the geometry
needed for one world.
