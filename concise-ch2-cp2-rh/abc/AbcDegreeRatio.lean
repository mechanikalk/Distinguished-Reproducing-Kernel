import AbcFixedDegree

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

/-- A positive label forces r < c. Raising the exponent therefore
    preserves that same observation, with no change of its index j. -/
theorem abc_mass_raise (w : rw_marked Q e o f M D P) {Y : X}
    (km : Within Q e o k m) (hit : AbcMass Q e o k Y a b j) :
    AbcMass Q e o m Y a b j := by
  obtain ⟨t,ht,kt⟩ := km
  obtain ⟨hj,nj,c,n,r,x,y,z,point,cY,ck,rk,jy,zx⟩ := hit
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨g,hg,_,rg⟩ := (abc_mass_support w point hj nj ck rk jy zx).1
  obtain ⟨C,ct,hC,_⟩ := abc_power w hc nc ht
  obtain ⟨R,rt,hR,nR,_⟩ := abc_power w hr nr ht
  have RC := abc_power_mono w hr hc ⟨g,hg,rg⟩ rt ct
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rk
  obtain ⟨U,hU,xC⟩ := cd_mul w hx hC
  obtain ⟨V,hV,yR⟩ := cd_mul w hy hR
  obtain ⟨L,hL,jV⟩ := cd_mul w hj hV
  obtain ⟨S,_,xR⟩ := cd_mul w hx hR
  have zR := am_compose w jy yR jV
  have LS := (abc_dilate w (count_mul w hj hy jy) hx hR nR
    (aq_comm w zR (cd_axis w hR)) (aq_comm w xR (cd_axis w hR))).mp zx
  have SU := abc_mul_mono w hx hC (abc_within_self w x) RC xR xC
  exact ⟨hj,nj,c,n,r,U,V,L,point,cY,rpow_add w ck ct kt xC,rpow_add w rk rt kt yR,jV,
    (abc_order w hU hL).resolve_left fun UL => read_no_back w LS (within_trans w SU UL)⟩

/-- For each requested factor l, just one exponent m at least l times
    the degree d must have an eventual count bound strictly below Y^d. -/
def AbcDegreeRatio (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ l, rc_count Q e o l → (¬ SameRow Q l o) →
    ∃ d m t Z, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ rc_count Q e o m ∧
      (¬ SameRow Q m o) ∧ am_mul Q e o l d t ∧ Within Q e o t m ∧
      rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
        ∃ W U, rc_count Q e o W ∧ rpow_at Q e o Y d U ∧ Smaller Q e o W U ∧
          AbcAtMost Q e o W (AbcMass Q e o m Y)

theorem abc_degree_ratio (w : rw_marked Q e o f M D P)
    (degree : AbcDegree Q e o e) : AbcDegreeRatio Q e o := by
  intro l hl nl
  obtain ⟨Z,hZ,nZ,all⟩ := degree l hl nl
  exact ⟨e,l,l,Z,count_one w,am_one_live w,hl,nl,am_one_right w (cd_axis w hl),
    abc_within_self w l,hZ,nZ,all⟩

theorem abc_ratio_tail (w : rw_marked Q e o f M D P)
    (ratio : AbcDegreeRatio Q e o) : AbcTail Q e o := by
  intro k hk _
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨d,m,t,Z,hd,nd,_,_,ld,tm,hZ,nZ,all⟩ := ratio l (rc_succ hk kl) (roc_live w hk kl)
  refine ⟨Z,hZ,nZ,?_⟩
  intro a b c n r i x y point ki ck ri yx
  have hc := (abc_positive w point).1
  refine (abc_order w hc hZ).resolve_right ?_
  intro Zc
  obtain ⟨W,U,_,cd,WU,cap⟩ := all c hc Zc
  have rl := rpow_move w ri am_refl ((an_group w).single ki kl) am_refl
  exact read_no_back w WU (abc_degree_lift w hd nd point kl ld ck rl yx cd
    (abc_fewer cap (fun _ _ _ => abc_mass_raise w tm)))

#print axioms abc_mass_raise
#print axioms AbcDegreeRatio
#print axioms abc_degree_ratio
#print axioms abc_ratio_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
