import BWyError
import BWySquare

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

/-- At the first power the omitted column starts at one. Two steps
    give a bound by the square of the depth, so the square estimate
    at the same prime covers the entire error. -/
theorem bwy_decay_prime (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hl : rc_count Q e o l) (two : IntrinsicSum Q e e q)
    (src : BOData Q e o F)
    (rule : ∀ p d u, CountPrime Q e o p → Smaller Q e o k p → Within Q e o p n →
      am_mul Q e o p p d → F p u →
      ∀ g v y, am_mul Q e o i i g → am_mul Q e o g l v →
        am_mul Q e o d u y → Within Q e o v y)
    (hp : CountPrime Q e o p) (kp : Smaller Q e o k p) (pn : Within Q e o p n)
    (dp : SameRow Q d p) (dm : am_mul Q e o p d m) (ml : CountDvd Q e o m l)
    (keep : BSpAvoid Q e o t d) (hu : rc_count Q e o u)
    (left : F d u) (right : BWyError Q e o G r t l d v) : Within Q e o v u := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have hd := count_move w hp.1 (am_rev dp)
  have nd : ¬ SameRow Q d o := fun dz => hp.2.1 (am_trans (am_rev dp) dz)
  have hv := (bwy_error w hA hB mask path hr cut ht nt hl).2 d v hd nd right
  have ar := cd_axis w hr.1
  obtain ⟨a,ha,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨y,ry⟩ := data.1 r hr.1 hr.2.1
  obtain ⟨x,ax⟩ := data.1 a ha (aq_live w rr hr.2.1 hr.2.1)
  obtain ⟨_,_,_,j,ie,yj⟩ := bpy_column w hA hB mask hr cut path
    (rpow_zero ar) (am_one_right w ar) (bk_unit w unit path) ry
  obtain ⟨_,_,_,s,iy,xs⟩ := bpy_column w hA hB mask hr cut path (rpow_one w ar) rr ry ax
  obtain ⟨g,hg,ii⟩ := cd_mul w hi hi
  have ij := am_move w ii am_refl (am_congr w (am_one_right w (cd_axis w hi)) ie
    am_refl am_refl) am_refl
  have xg := within_trans w xs (be_mono w hi yj iy ij)
  have pd := rpow_move w (rpow_one w (cd_axis w hp.1)) am_refl am_refl (am_rev dp)
  obtain ⟨z,lx,mv⟩ := bwy_error_read w hA hB mask path hr cut ht nt hl hp pd
    (am_one_live w) two dm (rpow_succ (rpow_one w ar) two rr) ax keep ml right
  obtain ⟨σ,_,gl⟩ := cd_mul w hg hl
  obtain ⟨c,_,mu⟩ := cd_mul w (count_mul w hp.1 hd dm) hu
  obtain ⟨a₁,pa⟩ := src.1 p hp.1 hp.2.1
  have au := src.2.2 p d a₁ u hp.1 hp.2.1 (am_rev dp) pa left
  have sc := rule p m a₁ hp kp pn (am_move w dm am_refl dp am_refl) pa g σ c ii gl
    (am_move w mu am_refl (am_rev au) am_refl)
  exact be_order w (count_mul w hp.1 hd dm) (aq_live w dm hp.2.1 nd) hv hu mv mu
    (within_trans w (be_mono w hl xg lx (aq_comm w gl (cd_axis w hl))) sc)

#print axioms bwy_decay_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
