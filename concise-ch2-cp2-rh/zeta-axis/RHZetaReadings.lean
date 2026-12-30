import RHZetaDiagonal
import RHPolarSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Consequences at a selected compact table. Arithmetic is compared
    after selection. No index or evaluation is part of the input. -/
def AxisReadings (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) : Prop :=
  ∃ o, Origin Q o ∧ (∃ i, Turn Q e o i) ∧
    (∀ i, Turn Q e o i → ∀ x, Gaussian Q e o i x ∧ ro_positive Q e o x ↔
      ∃ n : Nat, CountAt Q e o n.succ x) ∧
    (∀ n, ∃ x, CountAt Q e o n x) ∧
    (∀ n m x y, CountAt Q e o n x → CountAt Q e o m y → (SameRow Q x y ↔ n = m)) ∧
    (∀ n m x y z, CountAt Q e o n x → CountAt Q e o m y →
      am_mul Q e o x y z → CountAt Q e o (n*m) z) ∧
    (∀ n x, CountAt Q e o n x →
      (∀ d, NormAt Q e o x d ↔ CountAt Q e o (n*n) d) ∧
      ∃ c, K x x c ∧ CountAt Q e o ((n*n).succ * ((n*n).succ * (n*n).succ)) c) ∧
    ∀ (Y : Type) (start : Y) (op : Y → Y → Y) (F : Nat → Y) n x,
      CountAt Q e o n x → ∀ value,
      AxisSection Q e o K start op (fun c t => ∃ j, CountAt Q e o j c ∧ F j = t) x value ↔
        value = Nat.rec (motive := fun _ => Y) start
          (fun k v => let h := (k.succ*k.succ).succ
                      op v (F (h*(h*h)))) n

theorem zeta_solution (sol : rax_solution Q e K L) : AxisReadings Q e K := by
  obtain ⟨o,_,_,_,_,w,kval,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,ra_origin w,turn_exists w,fun _ hi _ => zeta_axis w hi,zeta_total w,
    fun _ _ _ _ => zeta_index w,fun _ _ _ _ _ => zeta_mul w,?_,
    fun _ start op F n _ => zeta_section w kval start op F n⟩
  intro n x hx
  obtain ⟨c,cc,_⟩ := (ac_total w x x).1
  have read := (kval x x c).mpr cc
  exact ⟨fun _ => zeta_square w hx,c,read,zeta_diagonal w kval hx read⟩

/-- Starting with either face recovers the same pair and thus
    the same finite observations in the normalized presentation. -/
theorem zeta_face (sol : rax_solution Q e K L) (ee : Q e e)
    (F : X → X → X → Prop) (side : F = K ∨ F = L) :
    let R := ContactLevel (Links F)
    Equivalent Q R ∧ R e e ∧ rax_solution R e K L ∧
      AxisReadings R e K ∧ hs_member K L (AxisReadings R e K) := by
  intro R
  have pair : rax_solution (Links F) e K L :=
    side.elim (fun h => h.symm ▸ (hs_both_inputs sol).1) (fun h => h.symm ▸ (hs_both_inputs sol).2)
  obtain ⟨loop,again⟩ := axisread_level pair
  have same : Equivalent Q R := fun x y =>
    (unitrow_readback sol ee x y).trans (unitrow_readback again loop x y).symm
  have out := zeta_solution again
  exact ⟨same,loop,again,out,(hs_member_rule again _).mp out⟩

#print axioms AxisReadings
#print axioms zeta_solution
#print axioms zeta_face
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
