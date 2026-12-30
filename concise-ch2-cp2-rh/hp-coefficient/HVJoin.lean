import HVCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f z x h u k y j : X}
variable {α β : Type} {ι : α} {κ : β}
variable {I : α → Prop} {J : β → Prop} {J₀ : ((X → X → X) × α × β) → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {H : (((X → X → X) × α × β) → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {U φ ρ : α → X} {V ψ σ : β → X}
variable {Δ : ((X → X → X) × α × β) → X}

/-- Join the supplied trials and sources at their common pair.
    Both tests evaluate the same boundary reading at the join. -/
theorem hv_join_at (w : rw_marked Q e o f M D P) (cover : HKCover I J ι κ J₀)
    (split : HKSplit Q ι κ F G H)
    (one : HRSide Q e o I F A z (fun i => Δ (HKLeft κ i)) x h u k φ ρ)
    (two : HRSide Q e o J G B z (fun i => Δ (HKRight ι i)) u k y j ψ σ) :
    HRSide Q e o J₀ H (HKJoin ι κ A B) z Δ x h y j (HKPut φ ψ) (HKPut ρ σ) := by
  obtain ⟨rx,rh,_,_,low,lo,test⟩ := one
  obtain ⟨_,_,ry,rj,high,hi,test'⟩ := two
  refine ⟨rx,rh,ry,rj,⟨u,low,high⟩,(hk_axis (Φ:=HKPut φ ψ) cover).mpr ⟨lo,hi⟩,?_⟩
  rintro ξ η Ψ Ω ⟨μ,trial,trial'⟩
  obtain ⟨a,l,p,left,hl,kp,la⟩ := test ξ μ _ _ trial
  obtain ⟨b,q,r,right,kq,jr,qb⟩ := test' μ η _ _ trial'
  obtain ⟨t,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨t,l,r,hr_test_split (U:=Δ) (Φ:=HKPut φ ψ) (Ρ:=HKPut ρ σ) (Ψ:=Ψ) («Σ»:=Ω)
    w split left right ab,hl,jr,az_rotate w ((ag_rows w am_refl am_refl (ap_unique w kp kq)).mp la) ab qb⟩

theorem hv_join (w : rw_marked Q e o f M D P) (cover : HKCover I J ι κ J₀)
    (split : HKSplit Q ι κ F G H)
    (one : HRSide Q e o I F A z U x h u k φ ρ)
    (two : HRSide Q e o J G B z V u k y j ψ σ) :
    HRSide Q e o J₀ H (HKJoin ι κ A B) z (HKPut U V) x h y j (HKPut φ ψ) (HKPut ρ σ) :=
  hv_join_at (Δ:=HKPut U V) w cover split one two

theorem hv_void (w : rw_marked Q e o f M D P) (cover : HKCover I J ι κ J₀)
    (split : HKSplit Q ι κ F G H)
    (one : HRSide Q e o I F A z (fun _ => o) x h u k φ ρ)
    (two : HRSide Q e o J G B z (fun _ => o) u k y j ψ σ) :
    HRSide Q e o J₀ H (HKJoin ι κ A B) z (fun _ => o) x h y j (HKPut φ ψ) (HKPut ρ σ) :=
  hv_join_at (Δ:=fun _ => o) w cover split one two

#print axioms hv_join_at
#print axioms hv_join
#print axioms hv_void
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
