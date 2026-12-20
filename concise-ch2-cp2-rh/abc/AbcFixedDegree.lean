import AbcMassLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d k l m n r x y U W : X}

/-- Fix the degree before choosing the index. The threshold can depend
    on the index, and the cardinal bound must lie strictly below Y^d. -/
def AbcDegree (Q : X → X → Prop) (e o d : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
        ∃ W U, rc_count Q e o W ∧ rpow_at Q e o Y d U ∧ Smaller Q e o W U ∧
          AbcAtMost Q e o W (AbcMass Q e o k Y)

/-- Raising c r^(k+1) < c c^k to degree d supplies every positive
    label through c^d at the common index (k+1)d. -/
theorem abc_degree_lift (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (point : AbcPoint Q e o a b c n r) (kl : IntrinsicSum Q k e l)
    (ld : am_mul Q e o l d m) (ck : rpow_at Q e o c k x)
    (rl : rpow_at Q e o r l y) (yx : Smaller Q e o y x)
    (cd : rpow_at Q e o c d U) (cap : AbcAtMost Q e o W (AbcMass Q e o m c)) :
    Within Q e o U W := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  have ny := abc_power_live w hr nr rl
  have hU := abc_power_count w hc cd
  obtain ⟨p,hp,cx⟩ := cd_mul w hc hx
  obtain ⟨q,hq,cy⟩ := cd_mul w hc hy
  have np := aq_live w cx nc (abc_power_live w hc nc ck)
  have nq := aq_live w cy nc ny
  have qp := (abc_dilate w hy hx hc nc cy cx).mp yx
  obtain ⟨P',pd,hP,_⟩ := abc_power w hp np hd
  obtain ⟨R,yd,hR,_⟩ := abc_power w hy ny hd
  obtain ⟨V,_,uR⟩ := cd_mul w hU hR
  have vp := abc_power_strict w hq nq hp np qp nd ((rpow_product w cy cd yd).mpr uR) pd
  have cm := abc_power_iterate w (rpow_succ ck kl cx) pd ld
  have rm := abc_power_iterate w rl yd ld
  refine cap U (fun i _ _ j => IntrinsicSum Q i e j) hU ?_ ?_
  · rintro i hi ⟨g,hg,ng,ig⟩
    obtain ⟨t,ht,tg⟩ := (rc_cases hg).resolve_left ng
    obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
    have hj := rc_succ hi ij
    have jU : Within Q e o j U :=
      ⟨t,ht,an_swap w (az_rotate w tg (an_swap w ij) (an_swap w ig))⟩
    obtain ⟨z,hz,jR⟩ := cd_mul w hj hR
    have zV := abc_mul_mono w hj hR jU (abc_within_self w R) jR uR
    have zp := (abc_order w hP hz).resolve_left (fun pz => read_no_back w vp (within_trans w pz zV))
    exact ⟨a,b,j,ij,hj,roc_live w hi ij,c,n,r,P',R,z,point,abc_within_self w c,cm,rm,jR,zp⟩
  exact fun _ _ _ _ _ _ _ _ ij ab _ _ jb => rc_injective w ij ab jb

theorem abc_degree_tail (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (lim : AbcDegree Q e o d) :
    AbcTail Q e o := by
  intro k hk _
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨m,hm,ld⟩ := cd_mul w (rc_succ hk kl) hd
  obtain ⟨Z,hZ,nZ,limit⟩ := lim m hm (aq_live w ld (roc_live w hk kl) nd)
  refine ⟨Z,hZ,nZ,?_⟩
  intro a b c n r i x y point ki ck ri yx
  have hc := (abc_positive w point).1
  refine (abc_order w hc hZ).resolve_right ?_
  intro Zc
  obtain ⟨W,U,_,cd,WU,cap⟩ := limit c hc Zc
  have rl := rpow_move w ri am_refl ((an_group w).single ki kl) am_refl
  exact read_no_back w WU (abc_degree_lift w hd nd point kl ld ck rl yx cd cap)

theorem abc_mass_degree (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (lim : AbcMassLimit Q e o) :
    AbcDegree Q e o d := by
  intro k hk nk
  obtain ⟨Z,hZ,nZ,limit⟩ := lim k hk nk
  refine ⟨Z,hZ,nZ,?_⟩
  intro Y hY ZY
  obtain ⟨W,hW,WY,cap⟩ := limit Y hY ZY
  obtain ⟨g,hg,_,Zg⟩ := ZY
  have nY := abc_add_live w hZ hg nZ Zg
  obtain ⟨U,yd,hU,_⟩ := abc_power w hY nY hd
  have YU := abc_radix_bound w nd hY nY yd
  exact ⟨W,U,hW,yd,(abc_order w hU hW).resolve_left
    (fun UW => read_no_back w WY (within_trans w YU UW)),cap⟩

#print axioms AbcDegree
#print axioms abc_degree_lift
#print axioms abc_degree_tail
#print axioms abc_mass_degree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
