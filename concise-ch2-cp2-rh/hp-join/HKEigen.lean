import HKMode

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

variable {U V Y Z : (X × (α → X)) × (X × (α → X))}

/-- Test an eigenpair inside the observed space alone. -/
def HKEigen (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (h : X)
    (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  HOAction Q e o F R U V ∧ (∃ m, HTPair Q e o F U U m ∧ ¬ SameRow Q m o) ∧
    ∀ W, HOSpace Q e o F R W → ∀ a b, HTPair Q e o F U W a →
      HTPair Q e o F V W b → am_mul Q e o h a b

/-- Agreement on the input and the output already forces equality
    with the scaled input, position by position. -/
theorem hk_vector (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ev : HKEigen Q e o F R h U V) (ha : am_mul Q e o h U.1.1 a)
    (hb : am_mul Q e o h U.2.1 b) :
    HKSame Q e o I V ((a,U.1.2),(b,U.2.2)) := by
  let Y := ((a,U.1.2),(b,U.2.2))
  have ru := ho_valid ev.1.1
  have rv := ho_valid ev.1.2.1
  have ry : HTValid Q e Y := ⟨am_closed w ha ru.1,am_closed w hb ru.2⟩
  obtain ⟨m,uu,_⟩ := ev.2.1
  obtain ⟨p,vu⟩ := ht_pair_total w idx rv ru
  obtain ⟨q,yu⟩ := ht_pair_total w idx ry ru
  obtain ⟨r,uv⟩ := ht_pair_total w idx ru rv
  obtain ⟨s,uy⟩ := ht_pair_total w idx ru ry
  obtain ⟨k,vv⟩ := ht_pair_total w idx rv rv
  obtain ⟨l,yy⟩ := ht_pair_total w idx ry ry
  obtain ⟨c,vy⟩ := ht_pair_total w idx rv ry
  obtain ⟨d,yv⟩ := ht_pair_total w idx ry rv
  have pq := am_congr w (ev.2.2 U ev.1.1 _ _ uu vu)
    (hk_scale w idx ha hb uu yu) am_refl am_refl
  have rs := am_star_congr w (ht_pair_star w idx vu uv) (ht_pair_star w idx yu uy) pq
  have kd := am_congr w (ev.2.2 V ev.1.2.1 _ _ uv vv)
    (hk_scale w idx ha hb uv yv) am_refl am_refl
  have dl := am_congr w (hk_scale w idx ha hb uv yv) (hk_scale w idx ha hb uy yy) am_refl rs
  have cl := am_star_congr w (ht_pair_star w idx yv vy) (ht_pair_star w idx yy yy) dl
  obtain ⟨_,t,_,diag,cross,gap,_,test⟩ := hk_pair_gap w idx vv yy vy yv
  have grp := an_group w
  have st := grp.single ((ag_rows w kd (am_rev cl) am_refl).mp diag) (an_swap w cross)
  exact test.mp (grp.cancel gap (grp.reversible.toProbeSum.zero (ra_origin w) t).2 st)

/-- Every restricted eigenpair passes the entire ambient test.
    In particular, it has a continuation on that original relation. -/
theorem hk_full (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ev : HKEigen Q e o F R h U V) :
    HTEigen Q e o F R h U V ∧ HKNext Q e o F R U V ∧ am_star Q e o h h := by
  obtain ⟨m,uu,_⟩ := ev.2.1
  have ru := ho_valid ev.1.1
  obtain ⟨p,vu⟩ := ht_pair_total w idx (ho_valid ev.1.2.1) ru
  have rh := ad_axis w (ev.2.2 U ev.1.1 _ _ uu vu)
  obtain ⟨a,ha,_⟩ := am_total w rh U.1.1
  obtain ⟨b,hb,_⟩ := am_total w rh U.2.1
  have same := hk_vector w idx ev ha hb
  have ry : HTValid Q e ((a,U.1.2),(b,U.2.2)) := ⟨am_closed w ha ru.1,am_closed w hb ru.2⟩
  have full : HTEigen Q e o F R h U V := by
    refine ⟨ev.1.2.2,ev.2.1,?_⟩
    intro W rw x y uw vw
    obtain ⟨z,yw⟩ := ht_pair_total w idx ry rw
    exact am_move w (hk_scale w idx ha hb uw yw) am_refl am_refl
      (am_rev (hk_pair_change w idx same vw yw))
  exact ⟨full,hk_continue w idx full,ht_real w idx full⟩

#print axioms HKEigen
#print axioms hk_vector
#print axioms hk_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
