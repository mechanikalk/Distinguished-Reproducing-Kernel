import Drk.Papers.DistinguishedReproducingKernel.RecursiveReadout

/-!
Focused interface checks: integer-valued whole states have no real vector-space
structure, their second component evolves, and the input family may jump.
These are tests of the readout theorem, not complete DRK realizations.
-/

noncomputable section
namespace Drk.Audit.RecursiveReadoutChecks

open Drk.DRK Drk.DRK.RecursiveResponse Drk.DRK.ReturnBalance
open Drk.DRK.RecursiveReadout Filter Topology

private def proposal : ClosureProposal ℤ (ℤ × ℤ) where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun k s => s.1 = k
  action := fun s => some (s.1, (s.1, s.2 + 1))

private def domain : proposal.AdmittedDomain where
  admitted := fun s => s.1 = 1
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun h => h
  prior := by
    intro s hs
    refine ⟨(1, s.2 - 1), rfl, ?_⟩
    change some (1, (1, s.2 - 1 + 1)) = some (1, s)
    rw [sub_add_cancel, show (1, s.2) = s from Prod.ext hs.symm rfl]

private theorem branch : domain.ReproductiveBranch where
  nonempty := ⟨(1, 0), rfl⟩
  continues := by
    intro s hs
    refine ⟨(s.1, s.2 + 1), hs, ?_, hs⟩
    change some (s.1, (s.1, s.2 + 1)) = some (1, (s.1, s.2 + 1))
    rw [show s.1 = 1 from hs]

-- The whole state changes while its actual first output remains the kernel.
example : proposal.successor (1, 0) = (1, 1) := rfl

private def jumpingFamily (t : ℝ) : ℤ × ℤ :=
  (1, if t = 0 then 0 else 1)

private theorem jumping_admitted (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, domain.admitted (jumpingFamily t) :=
  Eventually.of_forall (fun _ => rfl)

-- No regularity of this arbitrary readout is requested, and there is no
-- derivative hypothesis on the jumping input family or integer successor.
example (readout : ℤ → ℝ) (j : ℕ) (t₀ : ℝ) :
    HasDerivAt (fun t => readout
      (kernelReturn proposal (orbit proposal j (jumpingFamily t)))) 0 t₀ :=
  orbit_kernel_readout_hasDerivAt_zero proposal domain branch readout
    jumpingFamily (jumping_admitted t₀) j

example (readout : ℤ → ℝ) (j : ℕ) (t₀ d : ℝ)
    (hd : HasDerivAt (fun t => readout
      (kernelReturn proposal (orbit proposal j (jumpingFamily t)))) d t₀) : d = 0 :=
  orbit_kernel_readout_derivative_eq_zero proposal domain branch readout
    jumpingFamily (jumping_admitted t₀) j hd

example (readout : ℤ → ℝ) (j : ℕ) (t₀ d : ℝ) (hne : d ≠ 0)
    (hd : HasDerivAt (fun t => readout
      (kernelReturn proposal (orbit proposal j (jumpingFamily t)))) d t₀) : False :=
  nonzero_orbit_kernel_readout_derivative_excludes_admission proposal domain branch
    readout jumpingFamily j hd hne (jumping_admitted t₀)

#print axioms orbit_kernel_readout_eq
#print axioms eventually_orbit_kernel_readout_eq
#print axioms orbit_kernel_readout_hasDerivAt_zero
#print axioms orbit_kernel_readout_derivative_eq_zero
#print axioms nonzero_orbit_kernel_readout_derivative_excludes_admission

end Drk.Audit.RecursiveReadoutChecks
