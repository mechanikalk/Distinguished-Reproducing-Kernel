import AbcSmoothWidth
import AbcSmoothEntry
import AbcSmoothFloor
import AbcSmoothList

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

variable {Y W U J V : X}

/-- Both columns use one dictionary. The square in the height
    ceiling is absorbed by taking twice the exponent once more. -/
theorem abc_smooth_pairs (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s Y, rc_count Q e o s → Smaller Q e o T s → am_mul Q e o s s Y →
        ∃ W U V, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ am_mul Q e o W W U ∧
          rpow_at Q e o U d V ∧ Smaller Q e o V s ∧
          AbcSmoothCodes Q e o W (fun x => AbcSmooth Q e o s x ∧ Within Q e o x Y) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,dd⟩ := plus d d
  obtain ⟨l,mm⟩ := plus m m
  have hm := count_add w hd hd dd
  obtain ⟨T,hT,nT,all⟩ := abc_smooth_width w (count_add w hm hm mm)
  refine ⟨T,hT,nT,?_⟩
  intro s Y hs Ts ss
  have more := Ts
  obtain ⟨a,ha,_,Ta⟩ := more
  have ns := abc_add_live w hT ha nT Ta
  have hY := count_mul w hs hs ss
  have sY := divisor_within w hs (aq_live w ss ns ns) ⟨s,hs,ss⟩
  have TY := (abc_order w hY hT).resolve_left fun YT => read_no_back w Ts (within_trans w sY YT)
  obtain ⟨W,L,hW,nW,Wl,LY,codes⟩ := all Y s hY TY hs ns sY
  obtain ⟨U,_,WW⟩ := cd_mul w hW hW
  obtain ⟨V,Wm,hV,_⟩ := abc_power w hW nW hm
  obtain ⟨b,Wd,_⟩ := abc_power w hW nW hd
  have Ud := (rpow_product w WW Wd Wd).mpr ((rpow_add_iff w Wd Wd dd).mp Wm)
  have VV := (rpow_add_iff w Wm Wm mm).mp Wl
  have Vs := (abc_order w hs hV).resolve_left fun sV =>
    read_no_back w LY (abc_mul_mono w hs hV sV sV ss VV)
  exact ⟨W,U,V,hW,nW,WW,Ud,Vs,codes⟩

/-- A label budget j^d ≤ X gives a listing bound of dth power
    strictly less than sX. The threshold depends only on d. -/
theorem abc_smooth_budget (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s k l x y, rc_count Q e o s → Smaller Q e o T s →
        rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
        rc_count Q e o x → (¬ SameRow Q x o) → am_mul Q e o s x y →
        ∃ V z, rc_count Q e o V ∧ (¬ SameRow Q V o) ∧
          rpow_at Q e o V d z ∧ Smaller Q e o z y ∧
          AbcAtMost Q e o V (fun a b j => AbcSmoothEntry Q e o s k l a b j ∧
            ∃ v, rpow_at Q e o j d v ∧ Within Q e o v x) := by
  obtain ⟨T,hT,nT,all⟩ := abc_smooth_pairs w hd
  refine ⟨T,hT,nT,?_⟩
  intro s k l x y hs Ts hk nk kl hx nx sx
  obtain ⟨Y,_,ss⟩ := cd_mul w hs hs
  obtain ⟨W,U,L,hW,nW,WW,Ud,Ls,codes⟩ := all s Y hs Ts ss
  have more := Ts
  obtain ⟨a,ha,_,Ta⟩ := more
  have ns := abc_add_live w hT ha nT Ta
  obtain ⟨J,R,hJ,nJ,Jd,Rx,top⟩ := abc_smooth_floor w hd nd hx nx
  have hU := count_mul w hW hW WW
  obtain ⟨V,hV,JU⟩ := cd_mul w hJ hU
  have hL := abc_power_count w hU Ud
  have hR := abc_power_count w hJ Jd
  obtain ⟨z,_,RL⟩ := cd_mul w hR hL
  obtain ⟨b,_,xL⟩ := cd_mul w hx hL
  have zb := abc_mul_mono w hR hL Rx (abc_within_self w L) RL xL
  have by' := (abc_dilate w hL hs hx nx xL (aq_comm w sx (cd_axis w hx))).mp Ls
  have zy := (abc_order w (count_mul w hs hx sx) (count_mul w hR hL RL)).resolve_left
    fun yz => read_no_back w by' (within_trans w yz zb)
  refine ⟨V,z,hV,aq_live w JU nJ (aq_live w WW nW nW),(rpow_product w JU Jd Ud).mpr RL,
    zy,abc_smooth_list w hW hJ codes WW JU ?_⟩
  rintro p q j ⟨hit,v,jd,vx⟩
  obtain ⟨sa,sb,hj,nj,_⟩ := abc_smooth_entry w hk nk kl hs ns ss hit
  exact ⟨sa,sb,hj,nj,top j v hj nj jd vx⟩

#print axioms abc_smooth_pairs
#print axioms abc_smooth_budget
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
