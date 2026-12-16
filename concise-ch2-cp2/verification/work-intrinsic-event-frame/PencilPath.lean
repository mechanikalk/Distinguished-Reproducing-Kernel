import AngularOrder

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F} {B : (P3 F → F) → F}

/-- The product through the squared direction between opposed chart marks. -/
def across (z : F) :=
  (compactPoint pe (z*z,𝟘)).1 * (compactPoint (z*z,𝟘) (-𝟙,𝟘)).1

theorem opposed (F : Type) [Fld F] :
    compactPoint pe ((-𝟙 : F),𝟘) = po := by
  change compactPoint (𝟙,𝟘) _ = (𝟘,𝟘)
  rw [reversed_axis]
  exact congrArg (fun a : F => (a,(𝟘 : F))) (by xring [cu])

theorem across_eq (z : F) :
    across z = cu (𝟙 + (z*z)†)*cu (𝟙 + -(z*z)) := by
  unfold across pe
  rw [reversed_axis,reversed_axis]
  dsimp only
  rw [one_mul,cjN,cj1,mul_neg,mul1]

theorem across_iff (z : F) : across z = 𝟘 ↔ (z*z)*(z*z) = 𝟙 := by
  rw [across_eq]
  constructor
  · intro h
    have nz {v : F} (n : v ≠ 𝟘) : cu v ≠ 𝟘 := mul_ne (mul_ne n n) n
    rcases Fld.dec (𝟙 + (z*z)†) 𝟘 with e|ne
    · have d := congrArg (fun t : F => t†) (neg_unique e)
      dsimp only at d
      rw [cjJ,cjN,cj1] at d
      rw [d]
      xring
    rcases Fld.dec (𝟙 + -(z*z)) 𝟘 with e|nf
    · rw [←sub_eq e,mul1]
    exact (mul_ne (nz ne) (nz nf) h).elim
  intro h
  rcases square_cases (h.trans (mul1 _).symm) with e|e
  · rw [e]
    xring [cu]
  rw [e]
  xring [cu]

theorem across_unit (u : z*z† = 𝟙) :
    across z = cu ((z*z)† + -(z*z)) := by
  have h : (𝟙 + (z*z)†)*(𝟙 + -(z*z)) = (z*z)† + -(z*z) := by
    refine Eq.trans (b:=((z*z)† + -(z*z)) + (𝟙 + -((z*z†)*(z*z†)))) ?_ ?_
    · xring
    rw [u]
    xring
  rw [across_eq,←h]
  xring [cu]

#print axioms across
#print axioms opposed
#print axioms across_eq
#print axioms across_iff
#print axioms across_unit
end Concise.FieldModel.AngularRead
