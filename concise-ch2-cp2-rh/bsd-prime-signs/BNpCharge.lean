import BNpParts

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

/-- On the covered prefix the reverse positive part is precisely
    the existing negative charge, in the same clearing. -/
theorem bnp_charge (w : rw_marked Q e o f M D P) (hl : rc_count Q e o l)
    (cover : BACovers Q e o n l) (scan : BOScan Q e o (BNpPart Q e o (BNpFlip Q o F) l) o n v) :
    BOScan Q e o (BACharge Q e o F l) o n v := by
  refine scan (fun d u => BACovers Q e o d l →
    BOScan Q e o (BACharge Q e o F l) o d u) (fun _ _ dz uz _ => bo_start dz uz) ?_ cover
  intro i d u v hi ih id' step all
  have hd := rc_succ hi id'
  have nd := roc_live w hi id'
  have prev := ih (fun m hm nm mi => all m hm nm (within_trans w mi ⟨e,count_one w,id'⟩))
  obtain ⟨dvd,t,read,ut⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w hd am_refl))
  obtain ⟨q,y,_,dq,⟨x,dx,xy⟩,cut⟩ := read.resolve_left
    (fun miss => miss.1 (all d hd nd (bo_inside w)))
  have ht := bnp_count w read
  refine bo_next hi prev id' (.inl ⟨dvd,t,⟨ht,x,dx,?_⟩,ut⟩)
  rcases cut with ⟨_,qy⟩|⟨⟨a,ha,_,ya⟩,tz⟩
  · obtain ⟨p,lx,_⟩ := am_total w (cd_axis w hl) x
    obtain ⟨r,_,dt⟩ := cd_mul w hd ht
    exact .inr ⟨p,r,lx,dt,ag_distrib w xy lx (am_compose w dq qy dt)
      (am_zero_right w (cd_axis w hl))⟩
  exact .inl ⟨count_move w ha (an_unique w ya (an_swap w xy)),tz⟩

#print axioms bnp_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
