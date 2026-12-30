import BWyDecayPrime
import BWyDecayPower
import BWsPack
import BWsEntry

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

/-- First powers spend the square estimate. Each higher power uses
    only the preceding nonunit power in its own column. -/
theorem bwy_decay_map (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hl : rc_count Q e o l) (two : IntrinsicSum Q e e q) (qi : am_mul Q e o q i k)
    (big : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → Smaller Q e o k p)
    (src : BOData Q e o F)
    (pos : ∀ d u, rc_count Q e o d → ¬ SameRow Q d o → F d u → rc_count Q e o u)
    (rule : ∀ p d u, CountPrime Q e o p → Smaller Q e o k p → Within Q e o p n →
      am_mul Q e o p p d → F p u →
      ∀ g v y, am_mul Q e o i i g → am_mul Q e o g l v →
        am_mul Q e o d u y → Within Q e o v y)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : Within Q e o d n)
    (left : F d u) (right : BWyError Q e o G r t l d v) :
    Within Q e o v u ∨ ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o j n ∧
      BWsNext Q e o d j ∧ ∀ a b c z, BWyError Q e o G r t l j a →
        am_mul Q e o q u b → am_mul Q e o q v c → IntrinsicSum Q b a z →
          Within Q e o c z := by
  have hu := pos d u hd nd left
  rcases hs_row_cases w v o with vo|nv
  · exact .inl ⟨u,hu,an_swap w ((rc_add_zero w vo).mpr am_refl)⟩
  obtain ⟨keep,p,j,β,m,_,_,hp,pow,nj,je,dm,_,_,pay⟩ :=
    right.resolve_left (fun miss => nv miss.2)
  have ml := (pay.resolve_left (fun miss => nv miss.2)).1
  obtain ⟨α,a,pa,aj,pd⟩ := (rpow_cases pow).resolve_left (fun miss => nj miss.1)
  have ha := bmo_count w hp.1 pa
  have divides : CountDvd Q e o p d := ⟨a,ha,pd⟩
  have kp := big p hp (keep p hp divides)
  rcases hs_row_cases w α o with az|nα
  · have ae := (rpow_zero_iff w (cd_axis w hp.1) az).mp pa
    have dp := am_congr w pd (am_one_right w (cd_axis w hp.1)) am_refl ae
    have pn := within_trans w (divisor_within w hp.1 nd divides) dn
    exact .inl (bwy_decay_prime w hA hB mask path hr cut ht nt hl two src rule hp kp pn
      dp dm ml keep hu left right)
  have ad : CountDvd Q e o a d := ⟨p,hp.1,aq_comm w pd (cd_axis w ha)⟩
  have bound := within_trans w (divisor_within w ha nd ad) dn
  refine .inr ⟨a,ha,bmo_live w hp.2.1 pa,bound,⟨p,α,hp,pa,nα,pd⟩,?_⟩
  intro y b c z prev qu qv bz
  obtain ⟨s,hs,_,ks⟩ := kp
  have hq := rc_succ (count_one w) two
  have cy := bwy_decay_power w hA hB mask path hr cut ht nt hl hq qi hp
    ⟨s,hs,ks⟩ pa nα aj pd je dm ml keep prev right qv
  exact within_trans w cy ⟨b,count_mul w hq hu qu,an_swap w bz⟩

#print axioms bwy_decay_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
