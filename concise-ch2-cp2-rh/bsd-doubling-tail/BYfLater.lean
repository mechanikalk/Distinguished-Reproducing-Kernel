import BYfPush
import BSpLayer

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

variable {E₀ : Prop}

/-- Carry the same orientation and the same alternative through
    every strictly later depth. The later row may be supplied by a
    different derivation from the original coefficient. -/
theorem byf_later (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (path : BORepeat Q e o F i G) (hz : Whole Q e o z)
    (run : BYfRun Q e o G z E₀) (ij : Smaller Q e o i j)
    (other : BORepeat Q e o F j H) : BYfRise Q e o H z E₀ := by
  obtain ⟨d,hd,nd,id'⟩ := ij
  obtain ⟨U,walk⟩ := bo_supply (F:=G) hd
  have line := bsp_join w path walk id'
  have data := (bo_layer w src line).2
  have out := (bo_layer w src other).2
  have same := (bo_total_iff w data out).mpr ((bo_layers w src src line other am_refl).mpr
    (fun a _ _ ha na => src.2.2 a a _ _ ha na am_refl))
  have rise : BYfRise Q e o U z E₀ := by
    refine (walk (fun a S => BOData Q e o S ∧ BYfRun Q e o S z E₀ ∧
      (¬ SameRow Q a o → BYfRise Q e o S z E₀)) ?_ ?_).2.2 nd
    · exact fun _ ao => ⟨(bo_layer w src path).2,run,fun na => (na ao).elim⟩
    intro a b S ih _
    have up := byf_push w ih.1 hz ih.2.1
    exact ⟨bo_repeat_data w ih.1,byf_run w up,fun _ => up⟩
  intro k hk
  rcases rise k hk with done|⟨b,hb,nb,all⟩
  · exact .inl done
  refine .inr ⟨b,hb,nb,?_⟩
  intro n u y s t hn bn total zu nn kt
  have nz : ¬ SameRow Q n o := by
    obtain ⟨r,hr,br⟩ := bn
    exact fun no => nb (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl no).mp br)).1
  obtain ⟨v,read⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  exact all n v y s t hn bn read
    (am_move w zu am_refl (am_rev (same n v u hn nz read total)) am_refl) nn kt

/-- One fixed multiple of the square dominating arbitrarily late
    readings on this side alone suffices to recover the alternative. -/
theorem byf_stop (w : rw_marked Q e o f M D P)
    (rise : BYfRise Q e o F z E₀) (hk : rc_count Q e o k)
    (often : ∀ b, rc_count Q e o b →
      ∃ n u y s t, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
        BOTotal Q e o F n u ∧ am_mul Q e o z u y ∧ am_mul Q e o n n s ∧
        am_mul Q e o k s t ∧ Within Q e o y t) : E₀ := by
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  rcases rise l (rc_succ hk kl) with done|⟨b,hb,_,all⟩
  · exact done
  obtain ⟨n,u,y,s,t,hn,nz,bn,total,zu,nn,kt,yt⟩ := often b hb
  have hs := count_mul w hn hn nn
  obtain ⟨v,_,ls⟩ := cd_mul w (rc_succ hk kl) hs
  rcases all n u y s v hn bn total zu nn ls with done|vy
  · exact done
  exact (read_no_back w (show Smaller Q e o t v from
    ⟨s,hs,aq_live w nn nz nz,ad_right w (an_group w) kl kt am_one_left ls⟩) (within_trans w vy yt)).elim

#print axioms byf_later
#print axioms byf_stop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
