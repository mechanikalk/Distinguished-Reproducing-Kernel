import BYcLift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At any depth obtain the specified level, or an actual
    violation on the starting coefficient beyond the prescribed cut. -/
theorem byc_level (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hN : rc_count Q e o N) (hJ : rc_count Q e o J) :
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o → ∀ l, rc_count Q e o l →
      BXyLevel Q e o (BNpOnly Q e o (BSpRough Q e o t G)) l ∨
        BXqSpike Q e o (BUCoeff Q e o A B h) N J := by
  refine (path (fun d U => BORepeat Q e o (BUCoeff Q e o A B h) d U ∧
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o → ∀ l, rc_count Q e o l →
      BXyLevel Q e o (BNpOnly Q e o (BSpRough Q e o t U)) l ∨
        BXqSpike Q e o (BUCoeff Q e o A B h) N J) ?_ ?_).2
  · exact fun _ ao => ⟨bo_begin ao,fun _ ht nt _ hl => bxy_level w hA hB mask nh ht nt hl hN hJ⟩
  rintro i j U ⟨prev,ih⟩ ij
  refine ⟨bo_more prev ij,?_⟩
  intro t ht nt l hl
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 prev
  have hj := rc_succ hi ij
  obtain ⟨r,k,u,two,hr,cut,rj,hu,nu,tu,big⟩ := bwy_transfer_cut w hA hB mask nh hj ht nt
  have next := bo_repeat_data w data
  have src := bnp_only w (bsp_rough_data w data hu nu)
  have dst := bnp_only w (bsp_rough_data w next hu nu)
  rcases byc_lift w src dst hj (bwy_step w hA hB mask prev ij hr cut hu nu two rj big)
    (ih u hu nu) l hl with level|done
  · exact .inl (byc_keep w dst (bnp_only w (bsp_rough_data w next ht nt))
      (fun _ _ => bwy_transfer_prefix w tu) level)
  exact .inr done

#print axioms byc_level
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
