import BWyTerm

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

/-- Match every nonzero earlier charge to its unique successor
    on the same column. The exclusion and clearing are fixed. -/
theorem bwy_map (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (keep : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → ¬ CountDvd Q e o p h)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n m)
    (hl : rc_count Q e o l) (cover : BACovers Q e o m l)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : Within Q e o d n)
    (mix : BWySum Q (BWySum Q (BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)))) l)
        (BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)))) l))
      (BWyError Q e o (BODiv Q e o G) r t l) d b)
    (left : BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t G))) l d u) :
    Within Q e o u b ∨
    ∃ α, rc_count Q e o α ∧ ¬ SameRow Q α o ∧ Within Q e o α m ∧
      BWsNext Q e o α d ∧
      ∀ c x y z, BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)))) l α c →
        am_mul Q e o e b x → am_mul Q e o e u y →
        IntrinsicSum Q x c z → Within Q e o y z := by
  obtain ⟨s,g,⟨v,v',right,other,vv'⟩,err,sg⟩ := mix
  rcases hs_row_cases w u o with uo|nu
  · have hg := (bwy_error w hA hB mask (bo_more path ij) hr cut ht nt hl).2 d g hd nd err
    have hs := count_add w (bnp_count w right) (bnp_count w other) vv'
    exact .inl ⟨b,count_add w hs hg sg,an_swap w ((rc_add_zero w uo).mpr am_refl)⟩
  obtain ⟨p,k,a,y,hp,pa,pd,_,ok,dy⟩ := bws_live_entry w left nu
  have div : CountDvd Q e o p d := ⟨a,bmo_count w hp.1 pa,pd⟩
  obtain ⟨α,hα,dm⟩ := cd_mul w hp.1 hd
  have nα := aq_live w dm hp.2.1 nd
  have room := bwy_room w hn nn nd dn hp div dm
  obtain ⟨β,kβ⟩ := (an_group w).reversible.toProbeSum.total k e
  refine .inr ⟨α,hα,nα,room,⟨p,β,hp,rpow_succ pa kβ pd,roc_live w (rpow_count pa) kβ,dm⟩,?_⟩
  intro c x y' z next bx uy xc
  have data := (bo_layer w (bu_reading w hA hB mask).1 (bo_more path ij)).2
  have dst := bnp_part w (bnp_flip w (bnp_only w (bsp_rough_data w data ht nt))) hl
  have vv := (ag_rows w am_refl (dst.2.2 d d v' v hd nd am_refl other right) am_refl).mp vv'
  have bc := (ag_rows w (am_congr w bx am_one_left am_refl am_refl) am_refl am_refl).mp xc
  have yu := am_congr w uy am_one_left am_refl am_refl
  have dl := cover d hd nd (within_trans w dn (count_square_bound w hn nn))
  exact within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr yu⟩
    (bwy_term w hA hB mask path ij hr cut ht nt hl hp (keep p hp (ok p hp div))
      pa pd dm dl (cover α hα nα room) ok dy left right next err vv sg bc)

#print axioms bwy_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
