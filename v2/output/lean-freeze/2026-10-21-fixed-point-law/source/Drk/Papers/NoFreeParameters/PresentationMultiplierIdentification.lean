import Drk.Papers.NoFreeParameters.PresentationScalarIdentification
import Drk.Papers.NoFreeParameters.FinitePhaseOrbitObstruction

/-!
Wire actual presentation limits into the four-scalar multiplier comparison.
StableAt and Realizes supply convergence; continuity of the SAME scalar
readout supplies its four scalar limits. A calculated product identity on
the finite values then passes to those limits.

Varying finite transports can also be compared with a fixed candidate
transport, but that comparison must be calculated on the same sequence.
An eventual scalar agreement is sufficient; whole-operator convergence,
injectivity of the scalar decoder, or equality of unrelated lifts is not
needed. None of those properties follows from limit uniqueness alone.
These are scalar or decoded-event topologies, with no continuity of spatial
derivative decoding on raw pointwise section limits asserted.
-/

noncomputable section
namespace Drk.FPL.PresentationMultiplierIdentification

open Filter Topology Drk.DRK
open FinitePhaseOrbitObstruction

/-- Four actual stable outputs supply the four scalar limits needed for the
multiplier comparison. Only the evaluated product identity is transferred. -/
-- Review role: MAIN | PresentationMultiplierIdentification.ratio_of_stable_readouts
theorem ratio_of_stable_readouts
    {S Y I : Type*} [TopologicalSpace Y]
    (B : Analytic.Presentations S Y I) (l : Filter I) [NeBot l]
    {sₐ sᵦ s𝒸 s𝒹 : S} {a b c d : Y}
    (ha : B.StableAt l sₐ a) (hb : B.StableAt l sᵦ b)
    (hc : B.StableAt l s𝒸 c) (hd : B.StableAt l s𝒹 d)
    (D : Y → ℂ) (hDa : ContinuousAt D a) (hDb : ContinuousAt D b)
    (hDc : ContinuousAt D c) (hDd : ContinuousAt D d)
    (pₐ : B.presentation sₐ) (pᵦ : B.presentation sᵦ)
    (p𝒸 : B.presentation s𝒸) (p𝒹 : B.presentation s𝒹)
    (hstage : ∀ᶠ j in l,
      D (B.value s𝒹 p𝒹 j) * D (B.value sₐ pₐ j) =
        D (B.value s𝒸 p𝒸 j) * D (B.value sᵦ pᵦ j)) :
    D d * D a = D c * D b := by
  exact ratio_of_scalar_limits l _ _ _ _ _ _ _ _
    (hDa.tendsto.comp (ha pₐ)) (hDb.tendsto.comp (hb pᵦ))
    (hDc.tendsto.comp (hc p𝒸)) (hDd.tendsto.comp (hd p𝒹)) hstage

/-- Realizes identifies the four actual outputs of this same presentation
family. It does not provide the finite product identity as an extra axiom. -/
-- Review role: MAIN | PresentationMultiplierIdentification.ratio_of_realized_readouts
theorem ratio_of_realized_readouts
    {K S I : Type*} [Zero K] [TopologicalSpace (K × S)]
    (B : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes B l P)
    {sₐ sᵦ s𝒸 s𝒹 : S} {a b c d : K × S}
    (ha : P.action sₐ = some a) (hb : P.action sᵦ = some b)
    (hc : P.action s𝒸 = some c) (hd : P.action s𝒹 = some d)
    (D : K × S → ℂ) (hDa : ContinuousAt D a) (hDb : ContinuousAt D b)
    (hDc : ContinuousAt D c) (hDd : ContinuousAt D d)
    (pₐ : B.presentation sₐ) (pᵦ : B.presentation sᵦ)
    (p𝒸 : B.presentation s𝒸) (p𝒹 : B.presentation s𝒹)
    (hstage : ∀ᶠ j in l,
      D (B.value s𝒹 p𝒹 j) * D (B.value sₐ pₐ j) =
        D (B.value s𝒸 p𝒸 j) * D (B.value sᵦ pᵦ j)) :
    D d * D a = D c * D b := by
  exact ratio_of_stable_readouts B l ((hreal _ _).mp ha) ((hreal _ _).mp hb)
    ((hreal _ _).mp hc) ((hreal _ _).mp hd) D hDa hDb hDc hDd
    pₐ pᵦ p𝒸 p𝒹 hstage

/-- A varying finite transport has the required scalar limit when its
evaluated scalar agrees eventually with a FIXED continuous candidate
transport on the SAME input sequence. No limit of operators is assumed. -/
-- Review role: BRIDGE | PresentationMultiplierIdentification.transported_scalar_limit
theorem transported_scalar_limit
    {S Y Z I : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (B : Analytic.Presentations S Y I) (l : Filter I)
    {s : S} {y : Y} (hy : B.StableAt l s y) (p : B.presentation s)
    (V : I → Y → Z) (U : Y → Z) (hU : ContinuousAt U y)
    (D : Z → ℂ) (hD : ContinuousAt D (U y))
    (hstage : ∀ᶠ j in l, D (V j (B.value s p j)) = D (U (B.value s p j))) :
    Tendsto (fun j => D (V j (B.value s p j))) l (𝓝 (D (U y))) := by
  exact (hD.tendsto.comp (hU.tendsto.comp (hy p))).congr'
    (hstage.mono (fun _ h => h.symm))

/-- Two stable input sequences and their explicitly compared transported
sequences suffice for the same four-readout product. The varying transports
may differ off these scalar evaluations; only their calculated agreement
with the SAME fixed candidate transport is used. -/
-- Review role: MAIN | PresentationMultiplierIdentification.ratio_of_transported_readouts
theorem ratio_of_transported_readouts
    {S Y I : Type*} [TopologicalSpace Y]
    (B : Analytic.Presentations S Y I) (l : Filter I) [NeBot l]
    {s t : S} {x y : Y} (hx : B.StableAt l s x) (hy : B.StableAt l t y)
    (p : B.presentation s) (q : B.presentation t)
    (V : I → Y → Y) (U : Y → Y)
    (hUx : ContinuousAt U x) (hUy : ContinuousAt U y)
    (D : Y → ℂ) (hDx : ContinuousAt D x) (hDy : ContinuousAt D y)
    (hDUx : ContinuousAt D (U x)) (hDUy : ContinuousAt D (U y))
    (hcompareₓ : ∀ᶠ j in l, D (V j (B.value s p j)) = D (U (B.value s p j)))
    (hcompareᵧ : ∀ᶠ j in l, D (V j (B.value t q j)) = D (U (B.value t q j)))
    (hstage : ∀ᶠ j in l,
      D (V j (B.value t q j)) * D (B.value s p j) =
        D (V j (B.value s p j)) * D (B.value t q j)) :
    D (U y) * D x = D (U x) * D y := by
  exact ratio_of_scalar_limits l _ _ _ _ _ _ _ _
    (hDx.tendsto.comp (hx p)) (hDy.tendsto.comp (hy q))
    (transported_scalar_limit B l hx p V U hUx D hDUx hcompareₓ)
    (transported_scalar_limit B l hy q V U hUy D hDUy hcompareᵧ) hstage

open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open ActualBoundaryMarker ProducedPhaseFiberTransport

/-- Four identifications with the actual generated marker readouts SUPPLY
the product comparison. The actual ratio is calculated for the same input
unitary at both source states. No candidate product identity is an extra
premise. Candidate outputs may in particular be the four points of its
specified phase orbit, once their StableAt equations are established. -/
-- Review role: MAIN | PresentationMultiplierIdentification.ratio_of_actual_marker_comparisons
theorem ratio_of_actual_marker_comparisons
    {compact : Bool} {Index S Y I : Type*} [TopologicalSpace Y]
    (B : Analytic.Presentations S Y I) (l : Filter I) [NeBot l]
    (U : ActualPhaseCharacter.TransportGroup)
    {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    {sₐ sᵦ s𝒸 s𝒹 : S} {a b c d : Y}
    (ha : B.StableAt l sₐ a) (hb : B.StableAt l sᵦ b)
    (hc : B.StableAt l s𝒸 c) (hd : B.StableAt l s𝒹 d)
    (D : Y → ℂ) (hDa : ContinuousAt D a) (hDb : ContinuousAt D b)
    (hDc : ContinuousAt D c) (hDd : ContinuousAt D d)
    (pₐ : I → GeneratedSectionPresentations.Presentation (enrich s))
    (pᵦ : I → GeneratedSectionPresentations.Presentation (enrich t))
    (p𝒸 : I → GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U s)))
    (p𝒹 : I → GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U t)))
    (qₐ : B.presentation sₐ) (qᵦ : B.presentation sᵦ)
    (q𝒸 : B.presentation s𝒸) (q𝒹 : B.presentation s𝒹)
    (hcompareₐ : ∀ᶠ j in l, finitePhase s (pₐ j) = D (B.value sₐ qₐ j))
    (hcompareᵦ : ∀ᶠ j in l, finitePhase t (pᵦ j) = D (B.value sᵦ qᵦ j))
    (hcompare𝒸 : ∀ᶠ j in l,
      finitePhase (transportState compact Index U s) (p𝒸 j) = D (B.value s𝒸 q𝒸 j))
    (hcompare𝒹 : ∀ᶠ j in l,
      finitePhase (transportState compact Index U t) (p𝒹 j) = D (B.value s𝒹 q𝒹 j)) :
    D d * D a = D c * D b := by
  apply ratio_of_stable_readouts B l ha hb hc hd D hDa hDb hDc hDd qₐ qᵦ q𝒸 q𝒹
  filter_upwards [hcompareₐ, hcompareᵦ, hcompare𝒸, hcompare𝒹] with j hₐ hᵦ h𝒸 h𝒹
  rw [← hₐ, ← hᵦ, ← h𝒸, ← h𝒹]
  exact finite_readout_ratio U hs ht (pₐ j) (pᵦ j) (p𝒸 j) (p𝒹 j)

end Drk.FPL.PresentationMultiplierIdentification
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
