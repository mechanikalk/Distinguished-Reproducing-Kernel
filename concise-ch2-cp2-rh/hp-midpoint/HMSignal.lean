import HMRestrict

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

/-- An observed eigenpair transports a pairing with the test by
    multiplication, even when the value is zero. -/
theorem hm_signal (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ev : HKEigen Q e o F R h U V) (yz : HOAction Q e o F R Y Z)
    (uy : HTPair Q e o F U Y a) (uz : HTPair Q e o F U Z b) : am_mul Q e o h a b := by
  obtain ⟨_,vy⟩ := ht_pair_total w idx (ho_valid ev.1.2.1) (ho_valid yz.1)
  exact am_move w (ev.2.2 Y yz.1 _ _ uy vy) am_refl am_refl
    ((hk_symmetry w idx ev.1).2.2 Y Z yz _ _ vy uz)

theorem hm_pair_single (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (one : HTPair Q e o F U V a) (two : HTPair Q e o F U V b) : SameRow Q a b :=
  hk_pair_change w idx ⟨fun _ _ _ _ x y => am_congr w x y am_refl am_refl,
    fun _ _ _ _ x y => am_congr w x y am_refl am_refl⟩ one two

/-- At the same value, proportional initial readings propagate
    through the entire orbit, without assuming that their ratio exists. -/
theorem hm_propagate (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (one : HKEigen Q e o F R h U V) (two : HKEigen Q e o F R h Y Z)
    (un : HTPair Q e o F U N b) (yn : HTPair Q e o F Y N c)
    (bc : am_mul Q e o a b c) :
    ∀ S₀, HMOrbit Q e o F R N S₀ → HMRead Q e o F a U Y S₀ := by
  intro S₀ orbit
  refine orbit (HMRead Q e o F a U Y) ?_ ?_
  · exact fun _ _ up yp => am_move w bc am_refl (hm_pair_single w idx un up) (hm_pair_single w idx yn yp)
  intro B C ih act x y uc yc
  obtain ⟨p,ub⟩ := ht_pair_total w idx (ho_valid one.1.1) (ho_valid act.1)
  obtain ⟨q,yb⟩ := ht_pair_total w idx (ho_valid two.1.1) (ho_valid act.1)
  have pq := ih p q ub yb
  have px := hm_signal w idx one act ub uc
  have qy := hm_signal w idx two act yb yc
  obtain ⟨s,ha,_⟩ := am_total w (ad_axis w px) a
  obtain ⟨t,ax,_⟩ := am_total w (ad_axis w pq) x
  have eq := am_assoc w (aq_comm w ha (ad_axis w pq)) px (am_compose w ha pq qy) ax
  exact am_move w ax am_refl am_refl (am_rev eq)

/-- A nonzero eigenstate in the determined family cannot be missed
    at the initial observation. Apply propagation with factor zero. -/
theorem hm_detect (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (un : HTPair Q e o F U N a) : ¬ SameRow Q a o := by
  intro blank
  have full := hm_full w idx ev
  have oa := am_move (x:=a) w am_zero_left am_refl am_refl (am_rev blank)
  obtain ⟨m,uu,live⟩ := ev.2.1
  have all := hm_propagate w idx full full un un oa
  have mm := ev.1.1.2 o U U full.1.1 full.1.1 all _ _ uu uu
  exact live ((am_zero w mm).mpr (.inl am_refl))

#print axioms hm_signal
#print axioms hm_pair_single
#print axioms hm_propagate
#print axioms hm_detect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
