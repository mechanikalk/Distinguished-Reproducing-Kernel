import HMOrbit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

/-- Interchange two scalar weights on the same entry. -/
theorem hm_interchange (w : rw_marked Q e o f M D P)
    (ax : am_mul Q e o a x u) (bx : am_mul Q e o b x v)
    (av : am_mul Q e o a v y) (bu : am_mul Q e o b u z) : SameRow Q y z := by
  obtain ⟨_,ab,_⟩ := am_total w (ad_axis w ax) b
  exact am_congr w (am_compose w ab bx av)
    (am_compose w (aq_comm w ab (ad_axis w bx)) ax bu) am_refl am_refl

/-- If the readings of a supplied state decompose into two determined
    tests with a common weight, the state is itself determined. -/
theorem hm_join_reads (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (one : HMCore Q e o F R N U) (two : HMCore Q e o F R N V)
    (seen : HOSpace Q e o F R Y)
    (mix : ∀ B, HOSpace Q e o F R B → ∀ x y z,
      HTPair Q e o F B U x → HTPair Q e o F B V y → HTPair Q e o F B Y z →
      ∃ t, am_mul Q e o a x t ∧ IntrinsicSum Q t y z) :
    HMCore Q e o F R N Y := by
  refine ⟨seen,?_⟩
  intro b B C rb rc all s t by' cy
  obtain ⟨x,bu⟩ := ht_pair_total w idx (ho_valid rb) (ho_valid one.1)
  obtain ⟨y,bv⟩ := ht_pair_total w idx (ho_valid rb) (ho_valid two.1)
  obtain ⟨u,cu⟩ := ht_pair_total w idx (ho_valid rc) (ho_valid one.1)
  obtain ⟨v,cv⟩ := ht_pair_total w idx (ho_valid rc) (ho_valid two.1)
  obtain ⟨p,ax,py⟩ := mix B rb x y s bu bv by'
  obtain ⟨q,au,qv⟩ := mix C rc u v t cu cv cy
  have bx := one.2 _ _ _ rb rc all _ _ bu cu
  have by'' := two.2 _ _ _ rb rc all _ _ bv cv
  obtain ⟨m,bp,_⟩ := am_total w (ad_axis w bx) p
  obtain ⟨r,bs,_⟩ := am_total w (ad_axis w bx) s
  have qs := (ag_rows w (am_rev (hm_interchange w ax bx au bp)) am_refl am_refl).mp
    (ag_distrib w py bp by'' bs)
  exact am_move w bs am_refl am_refl ((an_group w).single qs qv)

#print axioms hm_interchange
#print axioms hm_join_reads
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
