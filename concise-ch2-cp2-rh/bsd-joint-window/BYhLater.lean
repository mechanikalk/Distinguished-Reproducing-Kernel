import BYhPush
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

variable {E₀ : Prop}

/-- Carry the same orientation and the same alternative through
    every strictly later depth. The later row may be supplied by a
    different derivation from the original coefficient. -/
theorem byh_later (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (path : BORepeat Q e o F i G) (hz : Whole Q e o z)
    (up : BYfRise Q e o (BODiv Q e o G) z E₀) (ij : Smaller Q e o i j)
    (other : BORepeat Q e o F j H) : BYfRise Q e o H z E₀ := by
  obtain ⟨d,hd,nd,id'⟩ := ij
  obtain ⟨U,walk⟩ := bo_supply (F:=G) hd
  have line := bsp_join w path walk id'
  have data := (bo_layer w src line).2
  have out := (bo_layer w src other).2
  have same := (bo_total_iff w data out).mpr ((bo_layers w src src line other am_refl).mpr
    (fun a _ _ ha na => src.2.2 a a _ _ ha na am_refl))
  have rise : BYfRise Q e o U z E₀ := by
    refine (walk (fun a S => BOData Q e o S ∧ BYfRise Q e o (BODiv Q e o S) z E₀ ∧
      (¬ SameRow Q a o → BYfRise Q e o S z E₀)) ?_ ?_).2.2 nd
    · exact fun _ ao => ⟨(bo_layer w src path).2,up,fun na => (na ao).elim⟩
    intro a b S ih _
    have next := bo_repeat_data w ih.1
    exact ⟨next,byf_push w next hz (byf_run w ih.2.1),fun _ => ih.2.1⟩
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

/-- One fixed signed multiplier works on every strictly later layer.
    Each alternative gives the simultaneous observation on G itself. -/
theorem byh_all (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hb : rc_count Q e o b) :
    ∃ z, Whole Q e o z ∧ ∀ j H, Smaller Q e o i j →
      BORepeat Q e o (BUCoeff Q e o A B h) j H →
        BYfRise Q e o H z (BYhHit Q e o G m b) := by
  obtain ⟨δ,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  obtain ⟨φ,hf,four⟩ := cd_mul w hd hd
  obtain ⟨σ,_,sq⟩ := cd_mul w hf hf
  obtain ⟨z,hz,low⟩ := byh_pulse w hA hB mask nh path hm nm hb two four sq
  have src := (bu_reading w hA hB mask).1
  have up := byh_push w (bo_layer w src path).2 hz two four sq low
  exact ⟨z,hz,fun _ _ => byh_later w src path hz up⟩

#print axioms byh_later
#print axioms byh_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
