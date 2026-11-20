import Drk.Papers.NoFreeParameters.SectionActionIdentification
open Matrix Drk.FPL.SectionActionIdentification
open Drk.FPL.KernelJetCarrier Drk.FPL.KernelSectionTransport
#print axioms kernelSection_injective
#print axioms label_intertwining_iff_sections
#print axioms intertwining_iff_coordinate_sections
#print axioms continuous_pullback
#print axioms intertwining_of_section_limits
example {n : ℕ} (compact : Bool) (F G U : Matrix (Fin n) (Fin n) ℂ) :
    G * U = U * F ↔ ∀ j : Fin n,
      pullback G (pullback U (kernelSection compact (n + 1) (Pi.single j (1 / 2 : ℂ)))) =
        pullback U (pullback F (kernelSection compact (n + 1) (Pi.single j (1 / 2 : ℂ)))) :=
  intertwining_iff_coordinate_sections compact (n + 1) (by omega) F G U (1 / 2) (by norm_num)
