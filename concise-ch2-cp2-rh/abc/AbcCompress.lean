import AbcSaving
import AbcBudget
import AbcReduction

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

variable {A B C E F G H I J K L N R S T U V W Y Z : X}

/-- Compare the sum of digit positions with the exponent budget.
    Both readings use the same base. -/
theorem abc_digit_gap (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (hc : rc_count Q e o c) (floor : AbcFloorPower Q e o B s v)
    (bp : rpow_at Q e o B j p) (cp : Within Q e o c p)
    (sy : rpow_at Q e o s l y) (cx : rpow_at Q e o c m x) (yx : Smaller Q e o y x)
    (lu : am_mul Q e o l v u) (mt : am_mul Q e o m j t) : Smaller Q e o u t := by
  obtain ⟨hs,a,ba,as'⟩ := floor
  have ha := abc_power_count w hB ba
  have hp := abc_power_count w hB bp
  obtain ⟨i,_,ai,_⟩ := rpow_total w (cd_axis w ha) (rpow_count sy)
  obtain ⟨r,_,pr,_⟩ := rpow_total w (cd_axis w hp) (rpow_count cx)
  have bi := abc_power_iterate w ba ai (aq_comm w lu (cd_axis w (rpow_count ba)))
  have br := abc_power_iterate w bp pr (aq_comm w mt (cd_axis w (rpow_count bp)))
  have iy := abc_power_mono w ha hs as' ai sy
  have xr := abc_power_mono w hc hp cp cx pr
  exact (abc_index_strict w hB eB bi br).mpr
    ((abc_order w (abc_power_count w hB br) (abc_power_count w hB bi)).resolve_left
      (fun ri => read_no_back w yx (within_trans w xr (within_trans w ri iy))))

/-- One index and threshold for all grouped exceptions at m.
    The two terms need only be counts. -/
theorem abc_compress (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ k h, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ a b c l s x y, rc_count Q e o a → rc_count Q e o b →
        IntrinsicSum Q a b c → IntrinsicSum Q m e l → AbcFactorTriple Q e o l a b c s →
        rpow_at Q e o c m x → rpow_at Q e o s l y → Smaller Q e o y x →
        Smaller Q e o h c → AbcShort Q e o k a b c := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨L,mL⟩ := plus m e
  obtain ⟨p,q,k,d,j,lp,pq,hk,nk,kd,dj,check⟩ := abc_budget w hm nm mL
  have hd := rc_succ hk kd
  have hj := rc_succ hd dj
  obtain ⟨h,hh,nh,takeBase⟩ := abc_scale w hd (roc_live w hk kd)
  refine ⟨k,h,hk,nk,hh,nh,?_⟩
  intro a b c l s x y ha hb sum ml groups cx sy yx height
  have hc := count_add w ha hb sum
  obtain ⟨B,base⟩ := takeBase c hc height
  have hB := base.1
  have eB := base.2.1
  obtain ⟨A,C,ba,bc,_,cc⟩ := base.2.2
  have Bj := rpow_succ ba dj bc
  obtain ⟨v,cols⟩ := abc_columns_exists w hB eB ha hb sum Bj cc groups
  have Ll := (an_group w).single mL ml
  have ll := (ag_rows w Ll Ll am_refl).mp lp
  have pl := (ag_rows w am_refl Ll am_refl).mp pq
  have floor := (abc_columns_bounds w hB eB ll pl cols).2.1
  obtain ⟨_,power,_⟩ := floor.2
  have hv := rpow_count power
  obtain ⟨z,vz⟩ := plus v q
  obtain ⟨u,_,lu⟩ := cd_mul w (rc_succ hm ml) hv
  obtain ⟨t,_,mt⟩ := cd_mul w hm hj
  have ut := abc_digit_gap w hB eB hc floor Bj cc sy cx yx lu mt
  have zk := check v z u t hv vz (am_move w lu (am_rev Ll) am_refl am_refl) mt ut
  exact ⟨d,j,B,l,p,q,s,v,z,kd,dj,base,ll,pl,cols,vz,zk⟩

theorem abc_digits_groups (w : rw_marked Q e o f M D P)
    (bound : AbcDigitBound Q e o) : AbcGroupBound Q e o := by
  intro m hm nm
  obtain ⟨k,h,hk,nk,hh,nh,compress⟩ := abc_compress w hm nm
  obtain ⟨t,ht,_,check⟩ := bound k hk nk
  obtain ⟨u,hu⟩ := (an_group w).reversible.toProbeSum.total h t
  have nu := fun uo => nh (ro_proper w (roc_nonnegative w hh) (roc_nonnegative w ht)
    ((ag_rows w am_refl am_refl uo).mp hu)).1
  refine ⟨u,count_add w hh ht hu,nu,?_⟩
  intro a b c l s x y ha hb na nb cop sum ml groups cx sy yx
  rcases abc_order w (count_add w ha hb sum) hh with ch|hc
  · exact within_trans w ch ⟨t,ht,hu⟩
  have short := compress _ _ _ _ _ _ _ ha hb sum ml groups cx sy yx hc
  exact within_trans w (check _ _ _ ha hb na nb cop sum short) ⟨h,hh,an_swap w hu⟩

/-- No statement about bounded height is needed to construct the
    compression or to prove its converse on individual points. -/
theorem abc_digits_iff_uniform (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcDigitBound Q e o :=
  ⟨fun h => abc_tail_digits w ((abc_tail_iff w).mp h),
    fun h => (abc_groups_iff w).mpr (abc_digits_groups w h)⟩

#print axioms abc_digit_gap
#print axioms abc_compress
#print axioms abc_digits_groups
#print axioms abc_digits_iff_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
