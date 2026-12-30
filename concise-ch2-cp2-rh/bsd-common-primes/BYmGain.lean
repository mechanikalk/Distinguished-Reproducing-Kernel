import BYmSplit
import BYmPay
import BYmRange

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

/-- A single threshold before the row, the earlier bound or its
    magnification. The estimate only uses strictly earlier readings. -/
def BYmGain (Q : X → X → Prop) (e o a b : X) : Prop :=
  ∀ G, BOData Q e o G →
    ∀ n r m k j v, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BYlCut Q e o n r →
      rc_count Q e o m → rc_count Q e o k → am_mul Q e o a m j →
      (∀ d u, rc_count Q e o d → ¬ SameRow Q d o → Smaller Q e o d n →
        BOTotal Q e o G d u → BEBox Q e o m k d u) →
      BYmMass Q e o G n r n v → BEBox Q e o j k n v

theorem bym_gain (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) :
    ∃ b, rc_count Q e o b ∧ BYmGain Q e o a b := by
  have grp := an_group w
  obtain ⟨p,two⟩ := grp.reversible.toProbeSum.total e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨f₁,hf,fa⟩ := cd_mul w hp ha
  obtain ⟨b,hb,range⟩ := bym_range w hf (aq_live w fa np na)
  refine ⟨b,hb,?_⟩
  intro G data n r m k j v hn nn bn cut hm hk am test mass
  obtain ⟨s,l,u,d,g,hs,ns,rs,sn,low,fu,dr,high,fl,gs⟩ := range n r hn bn cut
  obtain ⟨hr,nr,z,_,_,_,rr,nz,_⟩ := byl_cut w hn cut
  obtain ⟨x,y,left,right,xy⟩ := bym_split w data hn hr hs rs sn mass
  have hj := count_mul w ha hm am
  obtain ⟨c,hc,pj⟩ := cd_mul w hp hj
  have fm := am_compose w fa am pj
  have one := bym_pay w data hm hk hn nn test sn hr nr low hf fu dr fm left
  have more := bym_pay w data hm hk hn nn test (bo_inside w) hs ns high hf fl gs fm right
  obtain ⟨_,_,pk⟩ := cd_mul w hp hk
  have hv := bsz_div_scan w (fun _ _ _ _ term => term.1) mass
  exact be_reduce w hp np hj hk hn (.inl hv) pj pk
    (be_add w hc hk hk one more xy (ad_right w grp two am_one_left am_one_left pk))

#print axioms BYmGain
#print axioms bym_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
