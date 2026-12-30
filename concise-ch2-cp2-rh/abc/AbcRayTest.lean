import AbcRayForce
import AbcRayJump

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

variable {E H K V Y Z : X}

/-- At arbitrarily large ratios of index to modulus, one residue
    class of prime factors eventually disappears from the quotients. -/
def AbcRayStop (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ d K, IntrinsicSum Q e e d → rc_count Q e o K → (¬ SameRow Q K o) →
    ∃ V j H, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ AbcRayScale Q e o d K V j ∧
      rc_count Q e o H ∧ AbcRayStill Q e o j V H

/-- Allow continued changes. Only divisors whose own divisors
    all have the unit residue must obey the fixed power bound. -/
def AbcRaySmall (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ E, rc_count Q e o E ∧ (¬ SameRow Q E o) ∧
    ∀ d K, IntrinsicSum Q e e d → rc_count Q e o K → (¬ SameRow Q K o) →
      ∃ V j Z, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ AbcRayScale Q e o d K V j ∧
        rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
        ∀ Y x b L, rc_count Q e o Y → Smaller Q e o Z Y →
          AbcFirstInput Q e o j Y x → rc_count Q e o b → CountDvd Q e o b x →
          (∀ a, rc_count Q e o a → CountDvd Q e o a b → CongruentCount Q e o V a e) →
          rpow_at Q e o Y E L → Within Q e o b L

theorem abc_ray_stop (w : rw_marked Q e o f M D P)
    (all : AbcUniform Q e o) : AbcRayStop Q e o := by
  intro d K two hK nK
  have pd := abc_leg_two_prime w two
  obtain ⟨V,hV,dd⟩ := cd_mul w pd.1 pd.1
  obtain ⟨j,hj,KV⟩ := cd_mul w hK hV
  have nj := aq_live w KV nK (aq_live w dd pd.2.1 pd.2.1)
  obtain ⟨i,ji⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨H,hH,still⟩ := abc_ray_still_of_uniform w all hj nj V
  exact ⟨V,j,H,hj,nj,⟨o,e,d,i,j,rpow_null (cd_axis w pd.1) am_refl am_refl,
    am_one_right w (cd_axis w pd.1),dd,ji,KV,e,count_one w,ji⟩,hH,still⟩

theorem abc_ray_small (w : rw_marked Q e o f M D P)
    (stop : AbcRayStop Q e o) : AbcRaySmall Q e o := by
  refine ⟨e,count_one w,am_one_live w,?_⟩
  intro d K two hK nK
  obtain ⟨V,j,H,hj,nj,scale,hH,still⟩ := stop d K two hK nK
  obtain ⟨Z,first⟩ := abc_first_exists w hj hH
  refine ⟨V,j,Z,hj,nj,scale,first.1,first.2.1,?_⟩
  intro Y x b L hY ZY next hb bx good YL
  have nb : ¬ SameRow Q b o := by
    obtain ⟨_,_,mul⟩ := bx
    exact fun bo => next.2.1 ((am_zero w mul).mpr (.inl bo))
  have bZ := abc_ray_still_bound w hj hH first still hY next hb nb (fun p hp => good p hp.1) bx
  have yl := rpow_unique w (rpow_one w (cd_axis w hY)) YL
  obtain ⟨g,hg,_,Zg⟩ := ZY
  exact within_trans w (divisor_within w hb first.2.1 bZ)
    ⟨g,hg,(ag_rows w am_refl am_refl yl).mp Zg⟩

theorem abc_ray_uniform (w : rw_marked Q e o f M D P)
    (small : AbcRaySmall Q e o) : AbcUniform Q e o := by
  obtain ⟨E,hE,_,test⟩ := small
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨_,_,_,_,_,_,_,_,_,_,force⟩ := abc_ray_force w d E two hE
  apply abc_tail_uniform w
  intro k hk nk
  obtain ⟨_,K,_,_,hK,nK,send⟩ := force k hk nk
  obtain ⟨V,j,Z,hj,_,scale,hZ,nZ,check⟩ := test d K two hK nK
  refine ⟨Z,hZ,nZ,?_⟩
  intro a b c n r l x y point kl ck rl yx
  have pick := (abc_common_height w).mpr ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩
  obtain ⟨Y,L,B,hY,cY,YL,hB,_,LB,good,all⟩ := send V j hj scale c pick
  obtain ⟨z,first⟩ := abc_first_exists w hj hY
  have Bz := all z first.1 ((first.2.2 z first.1).mpr (cd_self w first.1))
  exact within_trans w cY ((abc_order w hY hZ).resolve_right
    (fun ZY => read_no_back w LB (check Y z B L hY ZY first hB Bz good YL)))

#print axioms AbcRayStop
#print axioms AbcRaySmall
#print axioms abc_ray_stop
#print axioms abc_ray_small
#print axioms abc_ray_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
