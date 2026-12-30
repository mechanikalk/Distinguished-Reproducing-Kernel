import HRSide

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b t z : X}
variable {α β : Type} {ι : α} {κ : β}
variable {I : α → Prop} {J : β → Prop} {J₀ : ((X → X → X) × α × β) → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {H : (((X → X → X) × α × β) → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {U Φ Ρ Ψ «Σ» : ((X → X → X) × α × β) → X}

/-- Sum the two responses, the two weighted inputs and the two source
    readings using the same split of the test table. -/
theorem hr_test_split (w : rw_marked Q e o f M D P) (split : HKSplit Q ι κ F G H)
    (left : HRTest Q e o F z (fun i => U (HKLeft κ i))
      (fun i => Φ (HKLeft κ i)) (fun i => Ρ (HKLeft κ i))
      (fun i => Ψ (HKLeft κ i)) (fun i => «Σ» (HKLeft κ i)) a)
    (right : HRTest Q e o G z (fun i => U (HKRight ι i))
      (fun i => Φ (HKRight ι i)) (fun i => Ρ (HKRight ι i))
      (fun i => Ψ (HKRight ι i)) (fun i => «Σ» (HKRight ι i)) b)
    (sum : IntrinsicSum Q a b t) : HRTest Q e o H z U Φ Ρ Ψ «Σ» t := by
  obtain ⟨a₁,m₁,b₁,n₁,t₁,ra₁,pm₁,zm₁,un₁,ab₁,tn₁⟩ := left
  obtain ⟨a₂,m₂,b₂,n₂,t₂,ra₂,pm₂,zm₂,un₂,ab₂,tn₂⟩ := right
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,aa⟩ := plus a₁ a₂
  obtain ⟨m,mm⟩ := plus m₁ m₂
  obtain ⟨d,zm,_⟩ := am_total w (ad_axis w zm₁) m
  obtain ⟨n,nn⟩ := plus n₁ n₂
  obtain ⟨s,tt⟩ := plus t₁ t₂
  exact ⟨r,m,d,n,s,
    (split (fun i => ap_value Q e o (Ρ i) («Σ» i)) r).mpr ⟨a₁,a₂,ra₁,ra₂,aa⟩,
    (split (fun i => ap_value Q e o (Φ i) (Ψ i)) m).mpr ⟨m₁,m₂,pm₁,pm₂,mm⟩,
    zm,(split (fun i => ap_value Q e o (U i) (Ψ i)) n).mpr ⟨n₁,n₂,un₁,un₂,nn⟩,
    raq_medial w ab₁ ab₂ aa (ag_distrib w mm zm₁ zm₂ zm) tt,
    raq_medial w tn₁ tn₂ tt nn sum⟩

/-- Feed both outgoing values into the second trial. At the common
    test position the two boundary readings then agree by rows. -/
theorem hr_drive_join (w : rw_marked Q e o f M D P) (cover : HKCover I J ι κ J₀)
    (split : HKSplit Q ι κ F G H) (first : HRDrive Q e o I F A)
    (second : HRDrive Q e o J G B) :
    HRDrive Q e o J₀ H (HKJoin ι κ A B) := by
  intro z U x h rz axis rx rh
  obtain ⟨lo,hi⟩ := (hk_axis cover).mp axis
  obtain ⟨u,k,φ,ρ,_,_,ru,rk,low,one,test⟩ := first z _ x h rz lo rx rh
  obtain ⟨y,j,ψ,σ,_,_,ry,rj,high,two,test'⟩ := second z _ u k rz hi ru rk
  refine ⟨y,j,HKPut φ ψ,HKPut ρ σ,rx,rh,ry,rj,⟨u,low,high⟩,
    (hk_axis (Φ:=HKPut φ ψ) cover).mpr ⟨one,two⟩,?_⟩
  rintro ξ η Ψ Ω ⟨μ,trial,trial'⟩
  obtain ⟨a,l,p,left,hl,kp,la⟩ := test ξ μ _ _ trial
  obtain ⟨b,q,r,right,kq,jr,qb⟩ := test' μ η _ _ trial'
  obtain ⟨t,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨t,l,r,hr_test_split (U:=U) (Φ:=HKPut φ ψ) (Ρ:=HKPut ρ σ) (Ψ:=Ψ) («Σ»:=Ω)
    w split left right ab,hl,jr,az_rotate w ((ag_rows w am_refl am_refl (ap_unique w kp kq)).mp la) ab qb⟩

#print axioms hr_test_split
#print axioms hr_drive_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
