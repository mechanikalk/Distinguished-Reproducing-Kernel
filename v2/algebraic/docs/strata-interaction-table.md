# Null/Internal/External Interaction Table

Status: C2.9 manuscript layer developed.

This note fixes the legal invariant for each pair of projective strata in the
CH2 calculus.

Notation:

```text
H_-  internal points: negative lines, the points of CH2 over C
H_0  null boundary: projectivized null cone
H_+  external poles: positive lines over C, or chosen anisotropic poles over a
     starred/finite field
```

Over `C`, these are the usual negative/null/positive strata for a Hermitian
form of signature `(2,1)`.  Over a general field with involution, `H_+` means
the chosen positive-pole or anisotropic polarity stratum supplied by the model.

## Domain Table

| Pair domain | Legal invariant | Geometric readout |
| --- | --- | --- |
| `H_- x H_-` | non-null pair `eta_H`, quadrance `q_H`, two-point Gram determinant | interior pair invariant; analytic distance is a later readout of `eta_H` |
| `H_- x H_0` | Hermitian boundary pairing `h(z,xi)` and normalized Poisson/horospherical kernels where a chart is chosen | interior-to-boundary kernel; `eta_H` is undefined because the boundary diagonal vanishes |
| `H_- x H_+` | non-null pair invariant plus incidence test `h(z,p)=0` | distance/position relative to the complex geodesic polar to `p`; incidence means the interior point lies on that geodesic |
| `H_0 x H_0` | boundary pairing, boundary cross-ratio, triple product, contact kernel | boundary CR/contact calculus; non-null quadrance is undefined; in CH2 distinct null points are nonorthogonal |
| `H_0 x H_+` | chain incidence `h(x,p)=0`, boundary-chain kernels, chain cross-ratio readouts | boundary point on/off the chain polar to `p` |
| `H_+ x H_+` | polar spread, positive-pole pair invariant, pole Gram determinant | spread/relative position of complex geodesics or chains |

## Denominator Rule

The pair invariant

```text
eta_H([z],[w]) = h(z,w)h(w,z) / (h(z,z)h(w,w))
```

is legal exactly on the non-null pair domain:

```text
h(z,z) != 0 and h(w,w) != 0.
```

If either entry is null, the calculus must use boundary primitives instead:

```text
h(x,y)
boundary cross-ratio
boundary triple product
CR/contact density
chain incidence h(x,p)=0
```

This prevents a common error: trying to force the non-null quadrance formula
onto the null boundary.

## Orthogonality Rule

Orthogonality has different meanings by domain:

```text
non-null/non-null: h(z,w)=0 gives q_H=1
negative/positive: h(z,p)=0 means z lies on the geodesic polar to p
null/positive: h(x,p)=0 means x lies on the boundary chain polar to p
null/null over CH2: distinct null points are not orthogonal
positive/positive: h(p,q)=0 is a pole-level relation between chains
```

In finite Hermitian models, the last three bullets are the incidence backbone
of the unital package.  The checked rank-two route packages the null/null
nonorthogonality and null/positive incidence laws through the standard Fin3
source object.

## Manuscript Theorem Layer

The manuscript now states reusable stratum-domain hypotheses:

```text
NonNullPair(A,B)       A,B != H_0
BoundaryPair(A,B)      A = B = H_0
InteriorBoundary(A,B)  {A,B} = {H_-,H_0}
InteriorPole(A,B)      {A,B} = {H_-,H_+}
BoundaryPole(A,B)      {A,B} = {H_0,H_+}
PolePair(A,B)          A = B = H_+
```

and proves the routing rule:

```text
eta_H and q_H are legal iff neither entry is H_0.
If an entry is H_0, use boundary/contact/chain primitives.
```

It also records the orthogonality readout by domain:

```text
non-null/non-null: h(u,v)=0 gives q_H=1
interior/pole:    h(u,p)=0 means membership in the polar geodesic
boundary/pole:    h(x,p)=0 means membership in the polar chain
boundary/boundary: distinct CH2 boundary points are nonorthogonal
pole/pole:        pole-level relation between chains
```

Core status:

| ID | Statement | Status |
| --- | --- | --- |
| DOM.1 | The six projective pair domains have named reusable hypotheses. | proved in manuscript |
| DOM.2 | Non-null pair invariants are legal exactly away from the boundary stratum. | proved in manuscript |
| DOM.3 | Boundary primitives are mandatory when a null entry occurs. | proved in manuscript |
| DOM.4 | Each of the six pair domains has an explicit primitive route. | proved in manuscript |
| DOM.5 | Orthogonality has a domain-dependent readout. | proved in manuscript |

## Lean-Facing API

Lean-facing file:

```text
Stage5CH2AlgebraicAPITarget.lean

structure CH2StrataInteractionAPI where
  nonNullPairDomain        : ...
  boundaryPairDomain       : ...
  interiorBoundaryDomain   : ...
  interiorPoleDomain       : ...
  boundaryPoleDomain       : ...
  polePairDomain           : ...
  pairInvariantDomainLaw   : ...
  boundaryPrimitiveLaw     : ...
  orthogonalityReadoutLaw  : ...
```
