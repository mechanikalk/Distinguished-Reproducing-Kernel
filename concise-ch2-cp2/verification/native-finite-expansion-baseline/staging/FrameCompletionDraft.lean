import Concise.CarriedArithmetic
import Concise.PowerCertificateSemantics

/-!
Independence of auxiliary projective frame completion for the existing literal
incidence recipes. A complex-linear equivalence fixing the calibrated number
line pointwise may move the transverse frame points. With the same inputs on
that line, each valid recipe has the same projective output in the moved frame.

The proof uses incidence and join/meet transport, not arithmetic coordinate or
readout correctness. It retains the existing complex vector space, linear
equivalence, projective scaling, and the explicit validity of every incidence
node. It does not construct a field from bare incidence, derive a calibration
from three rays, prove an arbitrary frame change extends, or eliminate the
scalar/module foundations. Natural powers are the existing finite Nat-indexed
incidence syntax. This statement concerns the full projective extension, not
closure of the noncompact ball or preservation of its Hermitian form.
-/
noncomputable section
namespace Concise.FrameCompletionDraft
open ProjectiveArithmetic ProjectiveArithmetic.Construction

/-- The line already carried by O and X; no arithmetic readout is used. -/
def numberLine : H := eval (frame 0 0) xAxis

/-- Move the auxiliary frame while retaining the same actual input vectors. -/
def completion (E : H ≃ₗ[ℂ] H) (p q : H) : Atom → H
  | .left => p
  | .right => q
  | a => E (frame p q a)

theorem completion_atoms (E : H ≃ₗ[ℂ] H)
    (hfix : ∀ v, Incident v numberLine → E v = v)
    (p q : H) (hp : Incident p numberLine) (hq : Incident q numberLine) :
    ∀ a, Equivalent (E (frame p q a)) (completion E p q a) := by
  intro a
  cases a <;> simp only [completion, frame]
  all_goals first
    | exact equivalent_refl _
    | rw [hfix p hp]; exact equivalent_refl _
    | rw [hfix q hq]; exact equivalent_refl _

/-- All node nondegeneracy is transported. If the literal final output is on
the fixed line, its projective value is unchanged. -/
theorem completion_independent (E : H ≃ₗ[ℂ] H)
    (hfix : ∀ v, Incident v numberLine → E v = v)
    (p q : H) (hp : Incident p numberLine) (hq : Incident q numberLine)
    (e : Construction .point) (hv : Valid (frame p q) e)
    (hout : Incident (eval (frame p q) e) numberLine) :
    Valid (completion E p q) e ∧
      Equivalent (eval (frame p q) e) (eval (completion E p q) e) := by
  have h := CarriedArithmetic.construction_transport E
    (completion_atoms E hfix p q hp hq) e hv
  exact ⟨h.1, by simpa only [CarriedArithmetic.typedAction, hfix _ hout] using h.2⟩

theorem meet_axis_left (p q : H) (l : Construction .line) :
    Incident (eval (frame p q) (.meet xAxis l)) numberLine :=
  meet_incident_left (eval (frame p q) xAxis) (eval (frame p q) l)

theorem meet_axis_right (p q : H) (l : Construction .line) :
    Incident (eval (frame p q) (.meet l xAxis)) numberLine :=
  meet_incident_right (eval (frame p q) l) (eval (frame p q) xAxis)

/-- Axis return follows from the final meet in the actual syntax; no coordinate
formula, closure theorem, coefficient truth, or readout is supplied. -/
theorem add_completion_independent (E : H ≃ₗ[ℂ] H)
    (hfix : ∀ v, Incident v numberLine → E v = v)
    (p q : H) (hp : Incident p numberLine) (hq : Incident q numberLine)
    (hv : Valid (frame p q) addConstruction) :
    Valid (completion E p q) addConstruction ∧
      Equivalent (eval (frame p q) addConstruction)
        (eval (completion E p q) addConstruction) :=
  completion_independent E hfix p q hp hq addConstruction hv
    (meet_axis_right p q _)

theorem neg_completion_independent (E : H ≃ₗ[ℂ] H)
    (hfix : ∀ v, Incident v numberLine → E v = v)
    (p q : H) (hp : Incident p numberLine) (hq : Incident q numberLine)
    (hv : Valid (frame p q) negConstruction) :
    Valid (completion E p q) negConstruction ∧
      Equivalent (eval (frame p q) negConstruction)
        (eval (completion E p q) negConstruction) :=
  completion_independent E hfix p q hp hq negConstruction hv
    (meet_axis_left p q _)

theorem sub_completion_independent (E : H ≃ₗ[ℂ] H)
    (hfix : ∀ v, Incident v numberLine → E v = v)
    (p q : H) (hp : Incident p numberLine) (hq : Incident q numberLine)
    (hv : Valid (frame p q) subConstruction) :
    Valid (completion E p q) subConstruction ∧
      Equivalent (eval (frame p q) subConstruction)
        (eval (completion E p q) subConstruction) :=
  completion_independent E hfix p q hp hq subConstruction hv
    (meet_axis_right p q _)

theorem mul_completion_independent (E : H ≃ₗ[ℂ] H)
    (hfix : ∀ v, Incident v numberLine → E v = v)
    (p q : H) (hp : Incident p numberLine) (hq : Incident q numberLine)
    (hv : Valid (frame p q) mulConstruction) :
    Valid (completion E p q) mulConstruction ∧
      Equivalent (eval (frame p q) mulConstruction)
        (eval (completion E p q) mulConstruction) :=
  completion_independent E hfix p q hp hq mulConstruction hv
    (meet_axis_left p q _)

theorem power_returns_to_axis (p q : H) (n : Nat) :
    Incident (eval (frame p q) (PowerCertificateSemantics.powerConstruction n)) numberLine := by
  cases n with
  | zero => exact meet_axis_right p q _
  | succ n => exact meet_axis_left p q _

theorem power_completion_independent (E : H ≃ₗ[ℂ] H)
    (hfix : ∀ v, Incident v numberLine → E v = v)
    (p q : H) (hp : Incident p numberLine) (hq : Incident q numberLine)
    (n : Nat) (hv : Valid (frame p q) (PowerCertificateSemantics.powerConstruction n)) :
    Valid (completion E p q) (PowerCertificateSemantics.powerConstruction n) ∧
      Equivalent (eval (frame p q) (PowerCertificateSemantics.powerConstruction n))
        (eval (completion E p q) (PowerCertificateSemantics.powerConstruction n)) :=
  completion_independent E hfix p q hp hq _ hv (power_returns_to_axis p q n)

end Concise.FrameCompletionDraft
