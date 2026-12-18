import RHCutTerm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Multiplication by an element of [0,1] decreases a nonnegative
    value. The remainder is a product in the same scalar arithmetic. -/
theorem cut_factor (w : rw_marked Q e o f M D P) (px : ro_real_square Q e o x)
    (py : ro_real_square Q e o y) (ye : WindowLe Q e o y e)
    (xy : am_mul Q e o x y z) :
    ro_real_square Q e o z ∧ WindowLe Q e o z x := by
  obtain ⟨a,pa,ya⟩ := ye
  obtain ⟨b,xb,_⟩ := am_total w (ad_axis w xy) a
  exact ⟨ro_product w px py xy,b,ro_product w px pa xb,
    ag_distrib w ya xy xb (am_one_right w (ad_axis w xy))⟩

theorem cut_power (w : rw_marked Q e o f M D P) (px : ro_real_square Q e o x)
    (xe : WindowLe Q e o x e) (power : rpow_at Q e o x k t) :
    ro_real_square Q e o t ∧ WindowLe Q e o t e := by
  refine rpow_induct power (fun _ v => ro_real_square Q e o v ∧ WindowLe Q e o v e) ?_ ?_
  · intro _ _ _ ve
    exact ⟨ro_transport w (ro_unit w).1 (am_rev ve),o,ro_zero,(rc_add_zero w am_refl).mpr ve⟩
  intro _ _ _ _ _ ih _ mul
  obtain ⟨pv,vx⟩ := cut_factor w px ih.1 ih.2 mul
  exact ⟨pv,window_trans w vx xe⟩

/-- Every weight, including the moment orders, lies in [0,1/x²]. -/
theorem cut_bound (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (cx : rc_count Q e o x) (px : ro_positive Q e o x)
    (read : K x x c) (term : CutWeight Q e o K k j c t) :
    ro_real_square Q e o t ∧ ∃ u h, am_mul Q e o x u e ∧
      am_mul Q e o u u h ∧ WindowLe Q e o t h := by
  obtain ⟨u,v,a,b,g,h,xu,uv,uk,vj,ab,uu,hg⟩ := cut_decode w kval px read term
  have pu := cut_inverse w px xu
  obtain ⟨r,cr,rx⟩ := (rc_cases cx).resolve_left px.2
  obtain ⟨_,ur,_⟩ := am_total w (ad_axis w uu) r
  have vu := ag_distrib w rx ur (am_one_right w (ad_axis w uu)) (aq_comm w xu (ad_axis w uu))
  have same := (an_group w).cancel (an_swap w vu) uv am_refl
  have pv := ro_transport w (ro_product w pu.1 (roc_nonnegative w cr) ur) same
  obtain ⟨pa,ae⟩ := cut_power w pu.1 ⟨v,pv,uv⟩ uk
  obtain ⟨pb,be⟩ := cut_power w pv ⟨u,pu.1,an_swap w uv⟩ vj
  obtain ⟨pg,ga⟩ := cut_factor w pa pb be ab
  obtain ⟨pt,th⟩ := cut_factor w (ro_product w pu.1 pu.1 uu) pg (window_trans w ga ae) hg
  exact ⟨pt,u,h,xu,uu,th⟩

#print axioms cut_factor
#print axioms cut_power
#print axioms cut_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
