import AbcMirrorReturn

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

variable {Y C : X}

/-- The input of any passing return satisfies c² < 4x for every
    original height c it covers. This holds for every allowed lift. -/
theorem abc_mirror_floor (w : rw_marked Q e o f M D P)
    (pass : AbcMirrorPass Q e o k Y x) (pick : AbcEarlyHeight Q e o k c)
    (cY : Within Q e o c Y) (cc : am_mul Q e o c c C)
    (xx : IntrinsicSum Q x x u) (uu : IntrinsicSum Q u u v) : Smaller Q e o C v := by
  obtain ⟨hx,a,n,xa,an',_,all⟩ := pass
  obtain ⟨K,choice,Kn⟩ := all c cY pick
  obtain ⟨_,_,_,z,b,T,F,hz,ez,zz,cb,_,zT,TF,bF⟩ := abc_mirror_size w choice
  have zx := abc_tri_beyond w hz ez zz hx xa an' Kn
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have twice := (abc_dilate w hz hx hd nd ((ri_double w two).mpr zT) ((ri_double w two).mpr xx)).mp zx
  have hu := count_add w hx hx xx
  have Fv := (abc_dilate w (count_add w hz hz zT) hu hd nd
    ((ri_double w two).mpr TF) ((ri_double w two).mpr uu)).mp twice
  have Cb := am_congr w cc cb am_refl am_refl
  obtain ⟨g,hg,bg⟩ := bF
  obtain ⟨_,_,_,_,_,_,_,point,_⟩ := (abc_common_height w).mp pick
  have hc := (abc_positive w point).1
  exact abc_smooth_above w (count_mul w hc hc cc) (count_add w hu hu uu)
    ⟨g,hg,(ag_rows w Cb am_refl am_refl).mpr bg⟩ Fv

/-- One input through the original cutoff Y. Only one failing
    decomposition per selected height needs to be represented. -/
def AbcMirrorShort (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
        ∃ x u v C, AbcMirrorPass Q e o k Y x ∧ IntrinsicSum Q x x u ∧
          IntrinsicSum Q u u v ∧ am_mul Q e o Y Y C ∧ Within Q e o v C

/-- At each index a single full return can represent at least
    one lift for each selected original height. -/
def AbcMirrorCommon (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ n, AbcFullReturn Q e o n ∧ ∀ c, AbcEarlyHeight Q e o k c →
      ∃ K, AbcMirrorChoice Q e o k c K ∧ CountDvd Q e o K n

theorem abc_mirror_common (w : rw_marked Q e o f M D P) (all : AbcUniform Q e o) :
    AbcMirrorCommon Q e o := by
  intro k hk _
  obtain ⟨p,hp,np,index⟩ := abc_mirror_index w hk
  obtain ⟨n,ret,pass⟩ := (abc_tri_common w).mp all p hp np
  refine ⟨n,ret,?_⟩
  intro c pick
  obtain ⟨K,choice⟩ := abc_mirror_choice w pick
  exact ⟨K,choice,pass K (abc_mirror_pick w hp index choice)⟩

theorem abc_mirror_short (w : rw_marked Q e o f M D P)
    (common : AbcMirrorCommon Q e o) : AbcMirrorShort Q e o := by
  intro k hk nk
  obtain ⟨n,ret,all⟩ := common k hk nk
  obtain ⟨x,a,hx,xa,an'⟩ := (abc_return_read w).mp ret
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,xx⟩ := plus x x
  obtain ⟨v,uu⟩ := plus u u
  have hu := count_add w hx hx xx
  have hv := count_add w hu hu uu
  obtain ⟨Z,vZ⟩ := plus v e
  refine ⟨Z,rc_succ hv vZ,roc_live w hv vZ,?_⟩
  rintro Y hY ⟨t,ht,_,Zt⟩
  obtain ⟨C,_,YY⟩ := cd_mul w hY hY
  have vY := within_trans w (show Within Q e o v Z from ⟨e,count_one w,vZ⟩)
    (show Within Q e o Z Y from ⟨t,ht,Zt⟩)
  exact ⟨x,u,v,C,⟨hx,a,n,xa,an',ret,fun _ _ pick => all _ pick⟩,xx,uu,YY,
    within_trans w vY (count_square_bound w hY YY)⟩

theorem abc_mirror_uniform (w : rw_marked Q e o f M D P)
    (short : AbcMirrorShort Q e o) : AbcUniform Q e o := by
  apply abc_tail_uniform w
  intro k hk nk
  obtain ⟨Z,hZ,nZ,all⟩ := short k hk nk
  refine ⟨Z,hZ,nZ,?_⟩
  intro a b c n r l x y point kl ck rl yx
  have hc := (abc_positive w point).1
  refine (abc_order w hc hZ).resolve_right ?_
  intro Zc
  obtain ⟨_,_,_,_,pass,xx,uu,cc,le⟩ := all c hc Zc
  have pick := (abc_common_height w).mpr ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩
  exact read_no_back w (abc_mirror_floor w pass pick (abc_within_self w c) cc xx uu) le

#print axioms abc_mirror_floor
#print axioms AbcMirrorShort
#print axioms AbcMirrorCommon
#print axioms abc_mirror_common
#print axioms abc_mirror_short
#print axioms abc_mirror_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
