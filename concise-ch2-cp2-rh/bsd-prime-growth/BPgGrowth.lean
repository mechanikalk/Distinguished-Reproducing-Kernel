import BPgPrefix
import BPgLift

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

/-- The double total of the number of distinct prime divisors outside t
    eventually dominates every fixed multiple of the endpoint square.
    The cutoff depends only on t and the multiple. -/
theorem bpg_growth (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hk : rc_count Q e o k) :
    ∃ b, rc_count Q e o b ∧ ∀ n x u v, rc_count Q e o n → Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n x →
      am_mul Q e o n n u → am_mul Q e o k u v → Within Q e o v x := by
  refine bpg_lift w (bo_repeat_data w (bpg_unit w ht))
    (fun _ _ _ _ => bsz_div_scan w (bpg_pos w)) ?_ hk
  intro m hm
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨l,mm⟩ := plus m m
  have hl := count_add w hm hm mm
  obtain ⟨b,hb,bound⟩ := bpg_prefix w hl t ht nt
  refine ⟨b,hb,?_⟩
  intro n x y hn bn scan mn
  obtain ⟨j,two⟩ := plus e e
  obtain ⟨z,xx⟩ := plus x x
  obtain ⟨u,_,ln⟩ := cd_mul w hl hn
  have hx := bsz_div_scan w (fun _ _ _ _ => bsz_div_scan w (bpg_pos w)) scan
  exact be_order w (rc_succ (count_one w) two) (ri_two_live w two)
    (count_mul w hm hn mn) hx ((ri_double w two).mpr (ad_right w grp mm mn mn ln))
      ((ri_double w two).mpr xx) (bound n x u z hn bn scan ln xx)

#print axioms bpg_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
