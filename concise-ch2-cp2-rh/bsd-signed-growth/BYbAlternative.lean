import BYbSpike
import BYbBound
import BYbMass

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

/-- At any precision, exhibit a small relative signed total or
    an actual violation of the proposed square bound. Neither
    a sign assumption nor a choice of prime family is required. -/
theorem byb_alternative (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hk : rc_count Q e o k) (hb : rc_count Q e o b) :
    BYbSmall Q e o (BUCoeff Q e o A B h) m b ∨ BXqSpike Q e o (BUCoeff Q e o A B h) k b := by
  have data := (bu_reading w hA hB mask).1
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨β,z,hβ,nβ,bβ,sign,dom⟩ :=
    byb_sign w hA hB mask nh (bo_begin (n:=o) am_refl) hm hb
  have cap : Box Q e o z m := by
    rcases sign with zm|zm
    · exact ⟨m,hm,bo_inside w,.inl zm⟩
    exact ⟨m,hm,bo_inside w,.inr (an_swap w zm)⟩
  have hz := bx_box_axis w cap
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  obtain ⟨q,hq,four⟩ := cd_mul w hp hp
  obtain ⟨l,hl,pm⟩ := cd_mul w hp hm
  obtain ⟨a,ha,ql⟩ := cd_mul w hq hl
  obtain ⟨c,hc,aa⟩ := cd_mul w ha ha
  obtain ⟨s,hs,mk⟩ := cd_mul w hm hk
  rcases byb_choose w hA hB mask nh (bo_begin (n:=o) am_refl) hh nh hc hs with
    ⟨t,j,i,ht,nt,clean,zero,scan,cj,it⟩|joint
  case inr => exact byb_mass w data hm hk mk joint hβ bβ hz cap dom
  obtain ⟨d,hd,tt⟩ := cd_mul w ht ht
  obtain ⟨u,βu⟩ := plus β e
  obtain ⟨v,hv,du⟩ := cd_mul w hd (rc_succ hβ βu)
  obtain ⟨γ,hγ,vv⟩ := cd_mul w hv hv
  obtain ⟨δ,Cz,_⟩ := am_total w (cd_axis w hγ) z
  obtain ⟨r,hr,Cm⟩ := cd_mul w hγ hm
  have step := byb_double w hA hB mask ht nt clean zero scan two four hm nm pm ql aa cj it
    tt hz cap hγ Cz dom
  have unit := byb_unit w data hz hγ Cz dom
  have seed := byb_floor w hβ nβ βu hv du vv unit step
  exact byb_spike w data hk hr (bq_box_mul w (be_self w hγ) cap Cz Cm) hβ nβ bβ hd
    (aq_live w tt nt nt) seed step

#print axioms byb_alternative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
