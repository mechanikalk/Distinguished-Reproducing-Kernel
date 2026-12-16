# Compact distance: exact source-scope assessment

This is an independent source-scope review, not a new Lean proof, a source correction, or a certification/status promotion. No main source, ledger, or status was changed by this review. The whole-statement count remains 21 pending actual integration, assembly and audit, as directed by the root agent.

The manuscript inspected is `/Users/socrates/projects/physics/fpl/concise-ch2-cp2/algebraic/compact-dual-invariants/tex/main.tex`.

## What the source actually says

- **300–310:** “Metric readout” is a **proposition**, not a definition. Its compact clause at 305–309 states `cos² d₊(u,v) = η₊(u,v)` with the usual Fubini–Study normalization.
- **312–329, especially 320–327:** Its proof uses the compact homogeneous lift `(1,u)` and explicitly invokes the standard projective formulas for the distances. It does not construct a path-length distance in this proof.
- **348–361:** “Unified metric tensor” identifies the displayed affine Hessian of the signed Kähler potential with the corresponding metric tensor. This is a separate assertion. These lines do not supply a formal equality between a tensor-defined path-length distance and the projective distance formula.
- **4189–4210:** The target corollary states the compact point-to-polar-line sine-square identity, the noncompact signed residual identity, and the normalized projected-norm formula on both faces.
- **4212–4237:** The compact proof uses orthogonal projection, a closest projective point, and the projective pair-modulus readout. It does not explicitly demand a construction of Riemannian path length or minimizing smooth geodesics. The noncompact clause is referred back to the algebraic residual formula.

## Two interpretations that must remain distinct

**Local metric-corollary interpretation.** A faithful formalization may choose the standard projective formula cited by the source as its constructive presentation of normalized Fubini–Study distance:

`d(X,Y) = arccos(sqrt(overlap(X,Y)))`, with values in `[0, π/2]`.

This choice must be documented; it is inaccurate to say that the manuscript literally defines distance by its proposition at line 307. Nevertheless, constructing this formula as a genuine metric on actual complex projective rays, proving its unit-phase quotient characterization and natural projective quotient topology, and proving the actual attained point-to-line infimum is a substantive realization of the source's locally specified distance. It is not merely assigning an arbitrary scalar readout the name “distance.” Under this presentation, a separate identification with a tensor-defined Riemannian path-length metric is not an additional written requirement of the local corollary at 4189–4237.

**Independent Riemannian/tensor interpretation.** A claim that this distance equals the path-length distance induced by the independently specified affine tensor at 348–361 requires an additional identification theorem. Equality of topologies alone does not prove equality of metrics, their scales, or their path lengths. Claims involving the manuscript's independently described geodesic radial normalization likewise require an explicit scale convention or conversion. These stronger assertions remain distinct from the local metric corollary.

The earlier assessment that a Riemannian identification was an unconditional prerequisite for the local corollary was therefore too strong. It applies to this stronger interpretation, not to every faithful constructive presentation of the corollary.

## What the inspected drafts establish

The frozen `/private/tmp/CompactAngularDistance.lean` (SHA256 `39fd6f403f748c3ae1ae8207cf18842b9f2aa8c3a31390596afd4624f45e87cc`) defines the angular formula and proves metric laws, separation of actual projective rays, the `[0, π/2]` bound, the attained minimum over unit complex phases, and the actual attained `Metric.infDist` sine-square identity for the polar projective line, including zero projection. Relevant declarations are `angularMetric` (155), `unit_phase_angle_minimum` (166), `angular_infDist_attained` (189), and `pointLineSpread_angular_infDist` (222).

The inspected `/private/tmp/CompactAngularTopology.lean` (SHA256 `0b24d02b500ad54f60fc1f7434a144faf926618e4b1e96cecd7b779a3a241cd3`) defines the natural topology independently by coinduction from nonzero homogeneous vectors and proves `quotientTopology_eq_angularTopology` and `angular_projection_quotient`. Thus natural quotient compatibility is derived, rather than built into the metric constructor. This review does not replace that module's compilation or axiom audit.

A small explicit lemma `cos²(angularDistance X Y) = overlap X Y`, together with its already established branch bounds, would make the chosen local source convention especially easy to audit. This is an integration suggestion, not a new proof claimed here. The target's existing noncompact/residual clauses must also be assembled when the whole corollary is integrated.

## Factor-two qualification

The source does not maintain one unambiguous compact distance scale everywhere:

- **305–309** uses `cos² d₊ = η₊`.
- **4190–4194** and **4221–4233** use the corresponding unhalved sine/cosine of `d_FS`.
- **8439–8440** gives the compact distance readout `2 arccos(sqrt(η₊))`.
- **748–756** uses `ρ = tan(r/2)` on the compact face.
- **1280–1312** calls `r₊` a geodesic radial coordinate and derives `ds₊ = 2 dρ/(1+ρ²)` and `r₊ = 2 arctan ρ`.
- **3523–3542** again uses the half-angle compact radial coordinate.

The later `r₊` can consistently denote twice the locally normalized `d_FS`; the source does not explicitly state that conversion. The two scales must not be identified silently. This review does not claim that differently named radial and projective distances are necessarily intended to be equal.

The distinction matters to the target formula, not just terminology. For a compact point and pole with overlap `η₊([x],[p]) = 1/2` and nonzero projection—for example lifts `x=(1,1,0)`, `p=(1,0,0)`—the locally normalized distance from `[x]` to the polar line is `π/4`, and its sine square is `1/2`. Substituting the doubled distance `π/2` instead gives sine square `1`. Hence the doubled convention cannot be substituted into line 4194 without changing the formula. This is a mathematical source-consistency example, not an additional formal Lean theorem claimed by this review.

Topology compatibility alone would not resolve this factor of two. The explicit angular formula, branch bound, unit-phase characterization and attained infimum specify the local scale. Any manuscript-wide consistency claim must separately address the tensor/radial conventions.
