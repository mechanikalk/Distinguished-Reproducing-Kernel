import Drk.Papers.NoFreeParameters.ActualRelativeScalarReadout

noncomputable section
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ProducedBoundaryResponse ActualBoundaryScalarReadout ActualBoundaryPhasePlane
open ActualBoundaryJetDescent ActualBoundaryPlaneExtension ActualRelativePhaseGenerator
open ActualRelativeScalarReadout

private theorem anchor_mem {compact : Bool} {Index : Type*}
    (s : State compact Index) : producedAnchor s ∈ actualPlane s :=
  Submodule.subset_span (by simp)

-- The actual jet remains at the original produced marker. The argument
-- rotates; transporting both would instead give the invariant kernel law.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    actualJet s ((comparison s t).mulVec (producedAnchor s)) =
      Complex.exp ((t : ℂ) * Complex.I) * (-(scalarVelocity compact : ℂ)) := by
  rw [actualJet_comparison hs (anchor_mem s)]
  have h : actualJet s (producedAnchor s) = -(scalarVelocity compact : ℂ) := by
    rw [actualJet_eq]
    simpa using markerJet_on_complex_line (compact := compact) (producedAnchor_normSq hs) 1
  rw [h]

-- Retain a genuinely complex combination of both real basis directions.
-- The quarter law acts on the entire plane, not just its anchor circle.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    (comparison s (Real.pi / 2)).mulVec ((2 + 3 * Complex.I) • producedAnchor s) =
      (-3 + 2 * Complex.I) • producedAnchor s := by
  have hv : (2 + 3 * Complex.I) • producedAnchor s ∈ actualPlane s := by
    rw [actualPlane_eq_phasePlane hs]
    exact mem_phasePlane_iff_complex_multiple.mpr ⟨_, rfl⟩
  rw [quarter_on_plane hs hv, smul_smul]
  congr 1
  calc
    Complex.I * (2 + 3 * Complex.I) = 2 * Complex.I + 3 * (Complex.I * Complex.I) := by ring
    _ = -3 + 2 * Complex.I := by rw [Complex.I_mul_I]; ring

-- The original different raw jet scales on the two signed faces survive;
-- neither the kernel nor its marker is renormalized by the identification.
example {Index : Type*} {s : State true Index}
    (hs : GluedAdmitted true Index s) :
    actualJet s ((comparison s (Real.pi / 2)).mulVec (producedAnchor s)) =
      (75 / 64 : ℂ) * Complex.I := by
  rw [quarter_on_plane hs (anchor_mem s), actualJet_eq,
    markerJet_on_complex_line (producedAnchor_normSq hs)]
  norm_num [scalarVelocity]

example {Index : Type*} {s : State false Index}
    (hs : GluedAdmitted false Index s) :
    actualJet s ((comparison s (Real.pi / 2)).mulVec (producedAnchor s)) =
      (64 / 27 : ℂ) * Complex.I := by
  rw [quarter_on_plane hs (anchor_mem s), actualJet_eq,
    markerJet_on_complex_line (producedAnchor_normSq hs)]
  norm_num [scalarVelocity]

-- The existing raw-jet equivalence, including its scale, identifies the
-- quarter everywhere on the actual plane.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (v : actualPlane s) :
    actualJetEquiv hs
        ⟨(comparison s (Real.pi / 2)).mulVec v,
          comparison_preserves_plane hs v.property (Real.pi / 2)⟩ =
      Complex.I * actualJetEquiv hs v := actualJetEquiv_quarter hs v

-- Renewed admission supplies the same statement at every actual recursive
-- event, with its entire retained indexed content, rather than only the seed.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (r : ℕ) :
    let x := ((gluedProposal compact Index).successor^[r]) s
    ∀ v ∈ actualPlane x,
      (comparison x (Real.pi / 2)).mulVec
        ((comparison x (Real.pi / 2)).mulVec v) = -v := by
  have hx := Drk.DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) hs r
  exact fun _ hv => quarter_square_on_plane hx hv

#print axioms comparison_on_plane
#print axioms comparison_preserves_plane
#print axioms markerJet_comparison
#print axioms actualJet_comparison
#print axioms quarter_on_plane
#print axioms actualJetEquiv_quarter
#print axioms quarter_square_on_plane
