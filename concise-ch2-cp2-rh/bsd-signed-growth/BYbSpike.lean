import BYbGrow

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

/-- Take the actual endpoint furnished by the iteration. A bound on
    that signed total is incompatible with the strict successor gain. -/
theorem byb_spike (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (data : BOData Q e o F) (hk : rc_count Q e o k)
    (hp : rc_count Q e o p) (cap : Box Q e o z p)
    (hβ : rc_count Q e o β) (nβ : ¬ SameRow Q β o) (bβ : Within Q e o b β)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (seed : BYbFloor Q e o F z β e R₀) (step : BYbDouble Q e o F d z β R₀) :
    R₀ ∨ BXqSpike Q e o F k b := by
  obtain ⟨i,hi,pk⟩ := cd_mul w hp hk
  obtain ⟨n,l,hn,nn,βn,il,late⟩ := byb_grow w hβ nβ hd nd seed step hi
  obtain ⟨x,read⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  obtain ⟨v,nv⟩ := (an_group w).reversible.toProbeSum.total n e
  have hv := rc_succ hn nv
  obtain ⟨u,hu,vv⟩ := cd_mul w hv hv
  obtain ⟨r,_,lu⟩ := cd_mul w (rc_succ hi il) hu
  obtain ⟨y,zx,_⟩ := am_total w (bx_box_axis w cap) x
  rcases late n v x u r y hn (bo_inside w) nv read vv lu zx with le|done
  case inr => exact .inl done
  obtain ⟨s,hs,sq⟩ := cd_mul w hn hn
  obtain ⟨a,_,ks⟩ := cd_mul w hk hs
  refine .inr ⟨n,x,s,a,hn,nn,within_trans w bβ βn,read,sq,ks,?_⟩
  intro box
  obtain ⟨t,_,is'⟩ := cd_mul w hi hs
  obtain ⟨j,_,iu⟩ := cd_mul w hi hu
  have yt := bk_upper w (bq_box_mul w cap box zx (bhc_assoc w pk ks is'))
  have tj := be_mono w hi (be_both w hn hv ⟨e,count_one w,nv⟩ sq vv) is' iu
  have nu := aq_live w vv (roc_live w hn nv) (roc_live w hn nv)
  exact read_no_back w ⟨u,hu,nu,ad_right w (an_group w) il iu am_one_left lu⟩
    (within_trans w le (within_trans w yt tj))

#print axioms byb_spike
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
