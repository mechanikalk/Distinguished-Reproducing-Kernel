import BranchScaleLater

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- The depths obtained by taking two successive levels exist
    at every index and strictly reflect the ordering of indices. -/
theorem branch_scale_tower (w : rw_marked Q e o f M D P) :
    let tower := fun t i n => ∃ x, rpow_at Q e o t i x ∧ rpow_at Q e o t x n
    ∀ t, IntrinsicSum Q e e t →
      (∀ i, rc_count Q e o i → ∃ n, tower t i n) ∧
      ∀ i n j m, tower t i n → tower t j m →
        (ro_less Q e o i j ↔ ro_less Q e o n m) := by
  intro tower
  intro t two
  constructor
  · intro i hi
    have ht := an_sum_axis w am_unit am_unit two
    obtain ⟨x,_,ix,_⟩ := rpow_total w ht hi
    obtain ⟨n,_,xn,_⟩ := rpow_total w ht (branch_power_cancel w two ix).1
    exact ⟨n,x,ix,xn⟩
  rintro i n j m ⟨x,ix,xn⟩ ⟨y,jy,ym⟩
  exact (branch_depth_order w t i x j y two ix jy).trans
    (branch_depth_order w t x n y m two xn ym)

#print axioms branch_scale_tower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
