import BYcAlternative
import BYcLevel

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

/-- The charge, first sum and double sum are taken on G at one
    endpoint. Each possible violation names its own original row. -/
theorem byc_meet (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hm : rc_count Q e o m) (hk : rc_count Q e o k)
    (hb : rc_count Q e o b) (hl : rc_count Q e o l) (hN : rc_count Q e o N) :
    BYbMeet Q e o G G s m k b l ∨ BXqSpike Q e o (BUCoeff Q e o A B h) N b := by
  rcases byc_level w hA hB mask nh path hN hb s hs ns l hl with ⟨c,hc,late⟩|bad
  case inr => exact .inr bad
  refine .inl ?_
  obtain ⟨d,hd,jump⟩ := byb_sign_jump w hA hB mask nh path hm
  obtain ⟨u,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  obtain ⟨t,ud⟩ := (an_group w).reversible.toProbeSum.total u d
  have hu := count_add w hb hc bc
  have bt := within_trans w ⟨c,hc,bc⟩ ⟨d,hd,ud⟩
  rcases byc_alternative w hA hB mask nh path hm hk (count_add w hu hd ud) with
    ⟨n,x,a,y,hn,nn,tn,read,cost,mx,cap⟩|⟨n,x,r,v,hn,nn,tn,rest⟩
  · have dn := within_trans w ⟨u,hu,an_swap w ud⟩ tn
    have cn := within_trans w ⟨b,hb,an_swap w bc⟩ (within_trans w ⟨d,hd,ud⟩ tn)
    exact .inl ⟨n,x,a,y,hn,nn,within_trans w bt tn,read,cost,mx,cap,
      fun _ _ _ scan total => jump n _ _ m _ hn dn scan total (be_self w hm),late n hn cn⟩
  exact .inr ⟨n,x,r,v,hn,nn,within_trans w bt tn,rest⟩

#print axioms byc_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
