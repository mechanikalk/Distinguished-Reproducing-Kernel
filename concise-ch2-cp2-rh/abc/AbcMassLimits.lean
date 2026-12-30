import AbcLight
import AbcHighException

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The multiplier L is arbitrary, with one threshold per exponent
    and L, common to every larger cutoff and every ordered sum. -/
def AbcMassSparse (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∀ L, rc_count Q e o L →
      ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
        ∀ Y, rc_count Q e o Y → Smaller Q e o z Y →
          ∃ W T, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ am_mul Q e o L W T ∧
            Smaller Q e o T Y ∧ AbcAtMost Q e o W (AbcMass Q e o k Y)

theorem abc_tail_mass (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (small : AbcLightSparse Q e o h v) (tail : AbcTail Q e o) : AbcMassSparse Q e o := by
  intro k hk nk L hL
  obtain ⟨x,hx,nx,light⟩ := abc_tail_light w hh nh hv nv hk nk tail
  obtain ⟨y,hy,_,count⟩ := small L hL
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  refine ⟨z,count_add w hx hy xy,abc_add_live w hx hy nx xy,?_⟩
  intro Y hY zY
  obtain ⟨xY,yY⟩ := abc_slot_split w hY hx hy xy zY
  obtain ⟨W,T,hW,nW,lw,ty,bound⟩ := count Y hY yY
  exact ⟨W,T,hW,nW,lw,ty,abc_fewer (bound k hk) (light Y hY xY)⟩

theorem abc_mass_limit (w : rw_marked Q e o f M D P)
    (small : AbcMassSparse Q e o) : AbcMassLimit Q e o := by
  intro k hk nk
  obtain ⟨z,hz,nz,all⟩ := small k hk nk e (count_one w)
  refine ⟨z,hz,nz,?_⟩
  intro Y hY zY
  obtain ⟨W,T,hW,_,eW,⟨d,hd,nd,td⟩,bound⟩ := all Y hY zY
  have tw := am_congr w eW am_one_left am_refl am_refl
  exact ⟨W,hW,⟨d,hd,nd,(ag_rows w tw am_refl am_refl).mp td⟩,bound⟩

theorem abc_mass_high (h v : X)
    (all : AbcMassLimit Q e o) : AbcHighLimit Q e o h v := by
  intro k hk nk
  obtain ⟨z,hz,nz,lim⟩ := all k hk nk
  refine ⟨z,hz,nz,?_⟩
  intro Y hY zY
  obtain ⟨W,hW,WY,cap⟩ := lim Y hY zY
  exact ⟨W,hW,WY,abc_fewer cap (fun _ _ _ hit => hit.1)⟩

#print axioms AbcMassSparse
#print axioms abc_tail_mass
#print axioms abc_mass_limit
#print axioms abc_mass_high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
