import BYfStart
import BYfLater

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

/-- Fix the sign on G before comparing with *any* later depth.
    The small reading always concerns G, including its cutoff. -/
theorem byf_all (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) (hb : rc_count Q e o b) :
    ∃ z, (SameRow Q z m ∨ IntrinsicSum Q z m o) ∧
      ∀ j H, Smaller Q e o i j → BORepeat Q e o (BUCoeff Q e o A B h) j H →
        BYfRise Q e o H z (BYbSmall Q e o G m b) := by
  obtain ⟨z,sign,run⟩ := byf_start w hA hB mask nh path hm hb
  have hz : Whole Q e o z := by
    rcases sign with eq|neg
    · exact .inl (count_move w hm (am_rev eq))
    exact .inr ⟨m,hm,an_swap w neg⟩
  exact ⟨z,sign,fun _ _ => byf_later w (bu_reading w hA hB mask).1 path hz run⟩

/-- A single side at one later layer suffices once its orientation
    is known. Neither the depth nor the samples must be uniform in z. -/
theorem byf_sample (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) (hb : rc_count Q e o b)
    (samples : ∀ z, (SameRow Q z m ∨ IntrinsicSum Q z m o) →
      ∃ j H k, Smaller Q e o i j ∧ BORepeat Q e o (BUCoeff Q e o A B h) j H ∧
        rc_count Q e o k ∧ ∀ d, rc_count Q e o d →
          ∃ n u y s t, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o d n ∧
            BOTotal Q e o H n u ∧ am_mul Q e o z u y ∧ am_mul Q e o n n s ∧
            am_mul Q e o k s t ∧ Within Q e o y t) :
    BYbSmall Q e o G m b := by
  obtain ⟨z,sign,all⟩ := byf_all w hA hB mask nh path hm hb
  obtain ⟨j,H,k,ij,other,hk,often⟩ := samples z sign
  exact byf_stop w (all j H ij other) hk often

#print axioms byf_all
#print axioms byf_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
