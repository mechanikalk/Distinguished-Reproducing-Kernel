import BWyDecayMap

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

/-- The total omitted-column error through n costs at most i copies
    of the clearing. Packing the higher powers against their distinct
    predecessors gives twice the error at most twice the square scan
    plus the same error. Cancel that shared summand. -/
theorem bwy_decay (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (nn : am_mul Q e o n n m) (cover : BACovers Q e o m l)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (two : IntrinsicSum Q e e q) (qi : am_mul Q e o q i k)
    (big : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → Smaller Q e o k p)
    (scan : BOScan Q e o (BWyError Q e o G r t l) o n x)
    (il : am_mul Q e o i l b) : Within Q e o x b := by
  obtain ⟨F,y,src,pos,left,bound,rule⟩ := bwy_square w hn hl nl nn cover hi ni two qi
  obtain ⟨out,nonneg⟩ := bwy_error w hA hB mask path hr cut ht nt hl
  have hq := rc_succ (count_one w) two
  obtain ⟨a,qy,_⟩ := am_total w (cd_axis w hq) y
  obtain ⟨c,qx,_⟩ := am_total w (cd_axis w hq) x
  obtain ⟨z,ax⟩ := (an_group w).reversible.toProbeSum.total a x
  have packed := bws_pack w (R := BWsNext Q e o) src out out nonneg hq left scan scan
    (fun _ _ _ => bwy_decay_map w hA hB mask path hr cut ht nt hl two qi big src pos rule)
    (fun _ _ _ _ => bws_inj w) qy qx ax
  exact within_trans w (be_skip w ((ri_double w two).mp qx) ax packed) (bound a b qy il)

#print axioms bwy_decay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
