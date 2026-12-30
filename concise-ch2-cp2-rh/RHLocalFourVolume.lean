import RHLocalPower


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F]

/-- Row indices of the minor deleting row r. At r=0 this is
    succession. A positive deletion keeps row zero in place. -/
def skipRow : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) Nat.succ
    (fun _ prev i => Nat.casesOn i 0 (fun j => Nat.succ (prev j)))

/-- Alternating sum on a finite prefix, starting with a plus. -/
noncomputable def alternating : Nat → (Nat → F) → F :=
  Nat.rec (motive := fun _ => (Nat → F) → F) (fun _ => 𝟘)
    (fun _ prev a => a 0 + -(prev (fun i => a (Nat.succ i))))

/-- Ordinary determinant by expansion in column zero. Only the
    leading n by n square of the argument is used. -/
noncomputable def determinant : Nat → (Nat → Nat → F) → F :=
  Nat.rec (motive := fun _ => (Nat → Nat → F) → F) (fun _ => 𝟙)
    (fun n prev A => alternating (Nat.succ n)
      (fun r => A r 0 * prev (fun i j => A (skipRow r i) (Nat.succ j))))

/-- The entries of the coordinate columns. -/
noncomputable def entry : Nat → Nat → F :=
  Nat.rec (motive := fun _ => Nat → F)
    (fun j => Nat.casesOn j 𝟙 (fun _ => 𝟘))
    (fun _ prev j => Nat.casesOn j 𝟘 prev)

/-- In the frame of the marked vector, form the backward response
    B(v) = D (v + φ(v)e) on every column. The whole row φ is free.
    The sign of the probe is included in φ. -/
noncomputable def response (φ : Nat → F) (i j : Nat) :=
  (𝟙 + φ 0) * (entry i j + φ j * entry i 0)

noncomputable def productPower (d : F) : Nat → F :=
  Nat.rec (motive := fun _ => F) 𝟙 (fun _ a => d * a)

theorem alternating_zero (n : Nat) (a : Nat → F) (z : ∀ i, a i = 𝟘) :
    alternating n a = 𝟘 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change a 0 + -(alternating n (fun i => a (Nat.succ i))) = 𝟘
    rw [ih _ (fun i => z (Nat.succ i)),z 0,neg_zero,add0]

theorem expand_first (n : Nat) (A : Nat → Nat → F) (z : ∀ i, A (Nat.succ i) 0 = 𝟘) :
    determinant (Nat.succ n) A =
      A 0 0 * determinant n (fun i j => A (Nat.succ i) (Nat.succ j)) := by
  let a := fun r => A (Nat.succ r) 0 * determinant n
    (fun i j => A (skipRow (Nat.succ r) i) (Nat.succ j))
  have empty := alternating_zero n a (fun i => by unfold a; rw [z i,zero_mul])
  change A 0 0 * determinant n (fun i j => A (Nat.succ i) (Nat.succ j)) +
    -(alternating n a) = _
  rw [empty,neg_zero,add0]

theorem tail_volume (n : Nat) (A : Nat → Nat → F) (d : F)
    (diag : ∀ i j, A i j = d * entry i j) : determinant n A = productPower d n := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    have z (i : Nat) : A (Nat.succ i) 0 = 𝟘 := (diag _ _).trans (mul_zero d)
    have t := ih (fun i j => A (Nat.succ i) (Nat.succ j))
      (fun i j => diag (Nat.succ i) (Nat.succ j))
    rw [expand_first n A z,t,diag 0 0]
    change d * 𝟙 * productPower d n = d * productPower d n
    rw [mul1]

/-- With n transverse columns there are n+1 coordinates. The
    distinguished column contributes two factors and the rest one
    each. This identity includes the singular case D = 0. -/
theorem response_volume (n : Nat) (φ : Nat → F) :
    determinant (Nat.succ n) (response φ) =
      productPower (𝟙 + φ 0) (Nat.succ (Nat.succ n)) := by
  let d := 𝟙 + φ 0
  have first : response φ 0 0 = d * d := by
    change d * (𝟙 + φ 0 * 𝟙) = _
    rw [mul1]
  have z (i : Nat) : response φ (Nat.succ i) 0 = 𝟘 := by
    change d * (𝟘 + φ 0 * 𝟘) = _
    rw [mul_zero,add0,mul_zero]
  have diag (i j : Nat) : response φ (Nat.succ i) (Nat.succ j) = d * entry i j := by
    change d * (entry i j + φ (Nat.succ j) * 𝟘) = _
    rw [mul_zero,add0]
  rw [expand_first n _ z,first,tail_volume n _ d diag]
  exact mulA _ _ _

theorem volume_at_unit (n : Nat) (φ : Nat → F) (unit : φ 0 = 𝟙) :
    determinant (Nat.succ n) (response φ) = twoPower F (Nat.succ (Nat.succ n)) := by
  rw [response_volume,unit]
  rfl

#print axioms skipRow
#print axioms alternating
#print axioms determinant
#print axioms entry
#print axioms response
#print axioms productPower
#print axioms alternating_zero
#print axioms expand_first
#print axioms tail_volume
#print axioms response_volume
#print axioms volume_at_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
