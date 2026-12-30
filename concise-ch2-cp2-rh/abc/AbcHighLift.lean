import AbcMassLift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c h k l n r v x y L W : X}

/-- Keep the labels whose hth power exceeds the vth power of the cutoff. -/
def AbcHigh (Q : X → X → Prop) (e o h v k Y a b j : X) : Prop :=
  AbcMass Q e o k Y a b j ∧
    ∃ x y, rpow_at Q e o j h x ∧ rpow_at Q e o Y v y ∧ Smaller Q e o y x

def AbcHighLimit (Q : X → X → Prop) (e o h v : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o z Y →
        ∃ W, rc_count Q e o W ∧ Smaller Q e o W Y ∧ AbcAtMost Q e o W (AbcHigh Q e o h v k Y)

/-- At twice the successor index, each label j = c+i with i below c
    satisfies j r^(2l) ≤ (c r^l)² < (c c^k)² and c^v < j^h. -/
theorem abc_high_lift (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hv : rc_count Q e o v) (vh : Smaller Q e o v h)
    (point : AbcPoint Q e o a b c n r) (kl : IntrinsicSum Q k e l)
    (ll : IntrinsicSum Q l l L) (ck : rpow_at Q e o c k x) (rl : rpow_at Q e o r l y)
    (yx : Smaller Q e o y x) (cap : AbcAtMost Q e o W (AbcHigh Q e o h v L c)) :
    Within Q e o c W := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨d,hd,de⟩ := (rc_cases point.1).resolve_left point.2.2.1
  have ec := (abc_slot_split w hc hd (count_one w) de
    ⟨b,point.2.1,point.2.2.2.1,point.2.2.2.2.2.1⟩).2
  obtain ⟨V,cV,hV,_⟩ := abc_power w hc nc hv
  obtain ⟨H,cH,_,_⟩ := abc_power w hc nc hh
  have VH := (abc_index_strict w hc ec cV cH).mp vh
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  obtain ⟨p,hp,cx⟩ := cd_mul w hc hx
  obtain ⟨q,hq,cy⟩ := cd_mul w hc hy
  have np := aq_live w cx nc (abc_power_live w hc nc ck)
  have nq := aq_live w cy nc (abc_power_live w hr nr rl)
  have qp := (abc_dilate w hy hx hc nc cy cx).mp yx
  obtain ⟨C,_,cc⟩ := cd_mul w hc hc
  obtain ⟨Y,hY,yy⟩ := cd_mul w hy hy
  obtain ⟨U,hU,pp⟩ := cd_mul w hp hp
  obtain ⟨Z,_,qq⟩ := cd_mul w hq hq
  obtain ⟨F,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have ZU := abc_power_strict w hq nq hp np qp (roc_live w (count_one w) two)
    (rpow_succ (rpow_one w (cd_axis w hq)) two qq)
    (rpow_succ (rpow_one w (cd_axis w hp)) two pp)
  have cl := rpow_succ ck kl cx
  refine cap c (fun i _ _ j => IntrinsicSum Q c i j) hc ?_ ?_
  · intro i hi ic
    obtain ⟨j,hj,⟨_,_,_,g,cg,gi⟩,m,hm,_,jm⟩ := abc_append w hc (count_one w) hi ec ic cc
    have gc := am_congr w cg (am_one_right w (cd_axis w hc)) am_refl am_refl
    have ci := (ag_rows w gc am_refl am_refl).mp gi
    have nj : ¬ SameRow Q j o := fun jo => nc (ro_proper w (roc_nonnegative w hc)
      (roc_nonnegative w hi) ((ag_rows w am_refl am_refl jo).mp ci)).1
    obtain ⟨z,hz,jY⟩ := cd_mul w hj hY
    have zZ := abc_mul_mono w hj hY ⟨m,hm,jm⟩ (abc_within_self w Y) jY (aq_quad w cy cy cc yy qq)
    have zU := (abc_order w hU hz).resolve_left
      (fun Uz => read_no_back w ZU (within_trans w Uz zZ))
    obtain ⟨J,jJ,hJ,_⟩ := abc_power w hj nj hh
    have HJ := abc_power_mono w hc hj ⟨i,hi,ci⟩ cH jJ
    have VJ := (abc_order w hJ hV).resolve_left
      (fun JV => read_no_back w VH (within_trans w HJ JV))
    exact ⟨a,b,j,ci,⟨hj,nj,c,n,r,U,Y,z,point,abc_within_self w c,
      rpow_add w cl cl ll pp,rpow_add w rl rl ll yy,jY,zU⟩,J,V,jJ,cV,VJ⟩
  exact fun _ _ _ _ _ _ _ _ ci cj _ _ ij => (an_group w).cancel ci cj ij

/-- A bound below the cutoff for high labels alone bounds all
    exceptional heights at the original index. -/
theorem abc_high_tail (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hv : rc_count Q e o v) (vh : Smaller Q e o v h)
    (all : AbcHighLimit Q e o h v) : AbcTail Q e o := by
  intro k hk _
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨L,ll⟩ := plus l l
  have hl := rc_succ hk kl
  have nL : ¬ SameRow Q L o := fun Lo => roc_live w hk kl
    (ro_proper w (roc_nonnegative w hl) (roc_nonnegative w hl)
      ((ag_rows w am_refl am_refl Lo).mp ll)).1
  obtain ⟨z,hz,nz,limit⟩ := all L (count_add w hl hl ll) nL
  refine ⟨z,hz,nz,?_⟩
  intro a b c n r i x y point ki ck ri yx
  have hc := (abc_positive w point).1
  refine (abc_order w hc hz).resolve_right ?_
  intro zc
  obtain ⟨W,_,Wc,cap⟩ := limit c hc zc
  have rl := rpow_move w ri am_refl ((an_group w).single ki kl) am_refl
  exact read_no_back w Wc (abc_high_lift w hh hv vh point kl ll ck rl yx cap)

#print axioms AbcHigh
#print axioms AbcHighLimit
#print axioms abc_high_lift
#print axioms abc_high_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
