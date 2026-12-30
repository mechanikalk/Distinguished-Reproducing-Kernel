import BWyTransferCut
import BWyLift
import BWyStep
import BWsTail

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Apply the square-endpoint estimate at one enlarged exclusion.
    Returning the discarded primes preserves its lower bound. -/
theorem bwy_transfer_next (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (all : ∀ s, rc_count Q e o s → ¬ SameRow Q s o →
      BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o s G)))
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G))) := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have hj := rc_succ hi ij
  obtain ⟨r,k,u,two,hr,cut,rj,hu,nu,tu,big⟩ := bwy_transfer_cut w hA hB mask nh hj ht nt
  have next := bo_repeat_data w data
  have src := bnp_only w (bsp_rough_data w data hu nu)
  have dst := bnp_only w (bsp_rough_data w next hu nu)
  exact bwy_transfer_keep w next ht nt hu nu tu (bwy_lift w src dst hj
    (bwy_step w hA hB mask path ij hr cut hu nu two rj big) (all u hu nu))

/-- If negative prime-power weight is unbounded after every finite
    exclusion at one layer, it is so at every layer. The supplied and
    requested layers need no ordering or common representatives. -/
theorem bwy_transfer_mass (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (all : ∀ s, rc_count Q e o s → ¬ SameRow Q s o →
      BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o s G)))
    (target : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t H)) := by
  have data := (bu_reading w hA hB mask).1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  refine (target (fun d U => BORepeat Q e o (BUCoeff Q e o A B h) d U ∧
    ∀ u, rc_count Q e o u → ¬ SameRow Q u o →
      BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o u U))) ?_ ?_).2 t ht nt
  · exact fun _ ao => ⟨bo_begin ao,fun _ hu nu => bwy_transfer_base w data one path all hu nu⟩
  rintro a b U ⟨earlier,ih⟩ ab
  exact ⟨bo_more earlier ab,fun _ hu nu =>
    bwy_transfer_next w hA hB mask nh earlier ab ih hu nu⟩

/-- Fading at one layer supplies unbounded negative prime-power weight
    at every requested depth after each finite exclusion. -/
theorem bwy_transfer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (thin : BOThin Q e o G)
    (target : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t H)) := by
  obtain ⟨q,two⟩ := (an_group w).reversible.toProbeSum.total e e
  exact bwy_transfer_mass w hA hB mask nh path
    (fun _ hs ns => (bws_tail w hA hB mask nh path thin two hs ns).2) target ht nt

#print axioms bwy_transfer_next
#print axioms bwy_transfer_mass
#print axioms bwy_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
