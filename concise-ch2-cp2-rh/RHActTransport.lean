import RHActUnit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- Transport the coefficient label alone while keeping both
    arguments literally unchanged. -/
theorem act_labels (s : rax_solution Q e K L) (t : rax_solution Q i U V)
    (d : Bridge Q Q R) (ei : R e i) (g : TableAction K R) :
    ∀ x y a c, R a c → (K x y a ↔ U x y c) ∧ (L x y a ↔ V x y c) := by
  obtain ⟨o,f,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨b,ob⟩ := d.left o
  obtain ⟨j,fj⟩ := d.left f
  have base : rax_solution Q i (ac_compact Q i b) (ac_partner Q i b) :=
    rax_solution_iff.mpr (au_build (rw_across d ei ob fj w))
  obtain ⟨u,v⟩ := rax_same_mark base t
  have h := (hs_same_group s R).2.mp g
  intro x y a c ac
  obtain ⟨p,px⟩ := d.right x
  obtain ⟨q,qy⟩ := d.right y
  exact ⟨(g.compares px qy a).symm.trans ((k p q a).trans
    ((un_compact d ei ob px qy ac).trans (u x y c))),
    (h.compares px qy a).symm.trans ((l p q a).trans
    ((un_partner d ei ob px qy ac).trans (v x y c)))⟩

/-- The same transport preserves scalar application at every
    argument. Neither the vector p nor the answer z moves. -/
theorem act_multiplier (s : rax_solution Q e K L) (d : Bridge Q Q R) (ei : R e i) (g : TableAction K R)
    (zero : Origin Q o) (blank : Origin Q b) :
    ∀ a c p z, R a c → (am_mul Q e o a p z ↔ am_mul Q i b c p z) := by
  obtain ⟨u,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨v,uv⟩ := d.left u
  have ou := (am_is_zero w).mp zero
  have vu := (am_is_zero w).mp ((d.origin uv).mp (ra_origin w))
  have vb := am_trans vu (am_rev ((am_is_zero w).mp blank))
  intro a c p z ac
  obtain ⟨x,xp⟩ := d.right p
  obtain ⟨y,yz⟩ := d.right z
  have same : am_mul Q e u a p z ↔ am_mul Q e u a x y :=
    ⟨(hs_action_linear w k l (hs_action_reverse g)).2.2.2
        (show Reverse R p x from xp) (show Reverse R z y from yz),
      (hs_action_linear w k l g).2.2.2 xp yz⟩
  have moved := same.trans (un_mul d ei uv ac xp yz)
  exact ⟨fun m => hs_rebase_mul w am_refl vb am_refl
      (moved.mp (hs_rebase_mul w am_refl ou am_refl m)),
    fun m => hs_rebase_mul w am_refl (am_rev ou) am_refl
      (moved.mpr (hs_rebase_mul w am_refl (am_rev vb) am_refl m))⟩

/-- For any two solutions there is a common transformation of
    the scalar labels of both faces. Each transformed scalar
    has exactly the same action on the original points. -/
theorem act_transport (s : rax_solution Q e K L) (t : rax_solution Q i U V)
    (zero : Origin Q o) (blank : Origin Q b) :
    ∃ R, Bridge Q Q R ∧ TableAction K R ∧ TableAction L R ∧ R e i ∧
      (∀ x y a c, R a c → (K x y a ↔ U x y c) ∧ (L x y a ↔ V x y c)) ∧
      ∀ a c p z, R a c → (am_mul Q e o a p z ↔ am_mul Q i b c p z) := by
  obtain ⟨R,d,g,h,ei⟩ := (act_orbit s).mp ⟨U,V,t⟩
  exact ⟨R,d,g,h,ei,act_labels s t d ei g,act_multiplier s d ei g zero blank⟩

/-- Relabelling a coefficient has a direct arithmetic description.
    It is its value on the new unit. -/
theorem act_value (s : rax_solution Q e K L) (ei : R e i) (g : TableAction K R)
    (zero : Origin Q o) (aAxis : Contact.A Q e a) :
    R a c ↔ am_mul Q e o a i c := by
  obtain ⟨u,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have uo := am_rev ((am_is_zero w).mp zero)
  have value {z : X} (az : R a z) : am_mul Q e u a i z :=
    (hs_action_linear w k l g).2.2.2 ei az (am_one_right w (frame_direction.mp aAxis))
  refine ⟨fun ac => hs_rebase_mul w am_refl uo am_refl (value ac),?_⟩
  intro m
  obtain ⟨z,az⟩ := g.total a
  have zc := am_congr w (value az) (hs_rebase_mul w am_refl (am_rev uo) am_refl m)
    am_refl am_refl
  exact g.respects am_refl ((hs_point_rows w k l z c).2.mp zc) az

#print axioms act_labels
#print axioms act_multiplier
#print axioms act_transport
#print axioms act_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
