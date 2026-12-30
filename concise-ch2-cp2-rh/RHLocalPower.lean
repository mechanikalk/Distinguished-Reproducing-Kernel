import RHLocalFour

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
open Concise.NativeIncidencePlane (Origin)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

/-- The values obtained by evaluating successive powers at 1 + 1. -/
noncomputable def twoPower (F : Type) [Fld F] : Nat → F :=
  Nat.rec (motive := fun _ => F) 𝟙 (fun _ a => (𝟙 + 𝟙) * a)

variable {F : Type} [Fld F]

/-- After doubling, the excess over the unit is the norm of a
    nonzero scalar. The extra unit rules out a vanishing norm. -/
theorem double_increment (r : F) :
    ∃ s : F, (𝟙 + 𝟙) * (𝟙 + r * r†) = 𝟙 + s * s† ∧ s ≠ 𝟘 := by
  obtain ⟨u,hu⟩ := Fld.pyth r r
  obtain ⟨s,hs⟩ := Fld.pyth (𝟙 : F) u
  change u * u† = r * r† + r * r† at hu
  change s * s† = 𝟙 * 𝟙† + u * u† at hs
  refine ⟨s,?_,?_⟩
  · rw [hs,hu]
    fring
  intro z
  have vanishes : (𝟙 : F) * 𝟙† + u * u† = 𝟘 :=
    hs.symm.trans ((congrArg (fun a => a * s†) z).trans (Fld.zero_mul _))
  exact Fld.one_ne_zero (Fld.aniso (𝟙 : F) u vanishes).1

theorem double_norm (F : Type) [Fld F] (n : Nat) :
    ∃ r : F, twoPower F n = 𝟙 + r * r† := by
  induction n with
  | zero =>
    refine ⟨𝟘,?_⟩
    change (𝟙 : F) = 𝟙 + 𝟘 * 𝟘†
    fring
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs,_⟩ := double_increment r
    refine ⟨s,?_⟩
    change (𝟙 + 𝟙) * twoPower F n = _
    rw [hr]
    exact hs

theorem double_unit (n : Nat) (h : twoPower F n = 𝟙) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨r,hr⟩ := double_norm F n
    obtain ⟨s,hs,ns⟩ := double_increment r
    change (𝟙 + 𝟙) * twoPower F n = 𝟙 at h
    rw [hr,hs] at h
    have z : s * s† = 𝟘 := Fld.add_cancel (h.trans (add0 _).symm)
    exact (mul_ne ns (cj_ne ns) z).elim

theorem double_nonzero : (𝟙 : F) + 𝟙 ≠ 𝟘 := by
  intro h
  have vanish : (𝟙 : F) * 𝟙† + 𝟙 * 𝟙† = 𝟘 := by
    rw [cj1,mul1]
    exact h
  exact Fld.one_ne_zero (Fld.aniso (𝟙 : F) 𝟙 vanish).1

/-- Cancel common doublings. The unit can only occur at step zero. -/
theorem double_injective (m n : Nat) : twoPower F m = twoPower F n → m = n := by
  induction m generalizing n with
  | zero =>
    intro eq
    exact (double_unit n eq.symm).symm
  | succ m ih =>
    cases n with
    | zero =>
      intro eq
      exact double_unit (Nat.succ m) eq
    | succ n =>
      intro eq
      change (𝟙 + 𝟙) * twoPower F m = (𝟙 + 𝟙) * twoPower F n at eq
      exact congrArg Nat.succ (ih n (ClaudeModel.mul_cancel double_nonzero eq))

#print axioms twoPower

#print axioms double_increment
#print axioms double_norm
#print axioms double_unit
#print axioms double_nonzero
#print axioms double_injective
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
