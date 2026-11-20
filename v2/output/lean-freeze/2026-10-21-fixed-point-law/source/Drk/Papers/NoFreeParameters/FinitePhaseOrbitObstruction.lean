import Drk.Papers.NoFreeParameters.ProducedPhaseFiberTransport
import Drk.Papers.NoFreeParameters.ScalarRelationPullback

/-!
A finite scalar test for the quaternionic phase obstruction. Only four
readouts and equality of the conjugator's two scalar ratios are required;
no global character, determinant of an RKHS operator, decoder bijection,
or invariant carrier is assumed. The actual complex input construction
supplies the ratio identity at every evaluated finite presentation.

A candidate must still supply that SAME comparison at its evaluated stages.
Quarter-phase agreement alone does not provide it. The limit bridge below
transfers a calculated comparison and does not manufacture one from Realizes.
-/

noncomputable section
namespace Drk.FPL.FinitePhaseOrbitObstruction

open Filter Topology

/-- Two quarter identities and a common conjugator ratio on four nonzero
scalar observations are incompatible. The ratio is cross-multiplied so no
choice of scalar multiplier or division is needed. -/
-- Review role: MAIN | FinitePhaseOrbitObstruction.no_quarter_square
theorem no_quarter_square (a b c d : ℂ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hquarter : b = Complex.I * a) (hreversed : c = Complex.I * d)
    (hratio : d * a = c * b) : False := by
  have he : c * a = -(c * a) := by
    calc
      c * a = (Complex.I * d) * a := by rw [hreversed]
      _ = Complex.I * (d * a) := by ring
      _ = Complex.I * (c * b) := by rw [hratio]
      _ = -(c * a) := by rw [hquarter]; ring_nf; simp
  have hz : (2 : ℂ) * (c * a) = 0 := by linear_combination he
  exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (mul_ne_zero hc ha)) hz

/-- Candidate inversion conjugacy reduces the second quarter identity to
another point of the same four-point orbit. Only the conjugator's ratio at
x and Ui x is compared; no all-input character law is a premise. -/
-- Review role: MAIN | FinitePhaseOrbitObstruction.no_inverting_orbit_of_ratio
theorem no_inverting_orbit_of_ratio {X : Type*} (Ui Uj : X ≃ X)
    (hflip : ∀ y, Uj (Ui (Uj.symm y)) = Ui.symm y)
    (D : X → ℂ) (x : X) (hx : D x ≠ 0) (hjx : D (Uj x) ≠ 0)
    (hquarter : D (Ui x) = Complex.I * D x)
    (hquarter' : D (Ui (Uj (Ui x))) = Complex.I * D (Uj (Ui x)))
    (hratio : D (Uj (Ui x)) * D x = D (Uj x) * D (Ui x)) : False := by
  have hconj : Ui (Uj (Ui x)) = Uj x := by
    have h := congrArg Ui (hflip (Uj x))
    simpa only [Uj.symm_apply_apply, Ui.apply_symm_apply] using h
  rw [hconj] at hquarter'
  exact no_quarter_square _ _ _ _ hx hjx hquarter hquarter' hratio

open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open ProducedPhaseCharacter ProducedPhaseFiberTransport ActualBoundaryMarker

/-- The same actual complex input transport has equal scalar ratios at any
two admitted inputs. This is calculated from produced sections, with every
indexed content component retained. -/
-- Review role: BRIDGE | FinitePhaseOrbitObstruction.actual_readout_ratio
theorem actual_readout_ratio (U : ActualPhaseCharacter.TransportGroup)
    {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t) :
    decodedPhase (transportState compact Index U t) * decodedPhase s =
      decodedPhase (transportState compact Index U s) * decodedPhase t := by
  rw [decodedPhase_transport _ U.property.1 ht, decodedPhase_transport _ U.property.1 hs]
  ring

/-- Every allowed exact finite expansion supplies that same four-readout
ratio comparison. No presentation may independently choose its phase value. -/
-- Review role: MAIN | FinitePhaseOrbitObstruction.finite_readout_ratio
theorem finite_readout_ratio (U : ActualPhaseCharacter.TransportGroup)
    {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (p : GeneratedSectionPresentations.Presentation (enrich s))
    (q : GeneratedSectionPresentations.Presentation (enrich t))
    (pU : GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U s)))
    (qU : GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U t))) :
    finitePhase (transportState compact Index U t) qU * finitePhase s p =
      finitePhase (transportState compact Index U s) pU * finitePhase t q := by
  simp only [finitePhase_eq_decoded]
  exact actual_readout_ratio U hs ht

/-- A comparison calculated on four scalar presentation sequences passes to
their limits. This needs neither a determinant nor differentiating a limit. -/
-- Review role: BRIDGE | FinitePhaseOrbitObstruction.ratio_of_scalar_limits
theorem ratio_of_scalar_limits {I : Type*} (l : Filter I) [NeBot l]
    (a b c d : I → ℂ) (a₀ b₀ c₀ d₀ : ℂ)
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hc : Tendsto c l (𝓝 c₀)) (hd : Tendsto d l (𝓝 d₀))
    (hstage : ∀ᶠ j in l, d j * a j = c j * b j) : d₀ * a₀ = c₀ * b₀ := by
  exact tendsto_nhds_unique ((hd.mul ha).congr' hstage) (hc.mul hb)


/-- The full finite scalar obstruction can be checked before the candidate
limit. Both quarter values and nonvanishing concern the same four limiting
readouts. No cross-family comparison is inferred from convergence alone. -/
-- Review role: MAIN | FinitePhaseOrbitObstruction.no_quarter_square_of_scalar_limits
theorem no_quarter_square_of_scalar_limits {I : Type*} (l : Filter I) [NeBot l]
    (a b c d : I → ℂ) (a₀ b₀ c₀ d₀ : ℂ)
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hc : Tendsto c l (𝓝 c₀)) (hd : Tendsto d l (𝓝 d₀))
    (hstage : ∀ᶠ j in l, d j * a j = c j * b j)
    (ha₀ : a₀ ≠ 0) (hc₀ : c₀ ≠ 0)
    (hquarter : b₀ = Complex.I * a₀) (hreversed : c₀ = Complex.I * d₀) : False := by
  exact no_quarter_square a₀ b₀ c₀ d₀ ha₀ hc₀ hquarter hreversed
    (ratio_of_scalar_limits l a b c d a₀ b₀ c₀ d₀ ha hb hc hd hstage)

end Drk.FPL.FinitePhaseOrbitObstruction
