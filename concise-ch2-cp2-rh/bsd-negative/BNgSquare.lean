import BMvReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A small enough upper bound on the prime value forces a
    negative value here or at the next power. Only a one-sided
    bound is needed. -/
theorem bng_square (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p q) (ii : am_mul Q e o i i J)
    (hb : rc_count Q e o b) (bb : am_mul Q e o b b E)
    (JE : IntrinsicSum Q J E N) (small : Smaller Q e o N p)
    (px : G p x) (xb : Within Q e o x b) :
    Smaller Q e o x o ∨ ∃ y, G q y ∧ Smaller Q e o y o := by
  have src := bu_reading w hA hB mask
  obtain ⟨hi,data⟩ := bo_layer w src.1 path
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have one := bk_unit w unit path
  obtain ⟨_,⟨r,_,hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨l,hl,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨g,pg⟩ := src.1.1 p hp.1 hp.2.1
  obtain ⟨a,ra⟩ := src.1.1 r hr.1 hr.2.1
  obtain ⟨u,ru⟩ := data.1 r hr.1 hr.2.1
  obtain ⟨z,lz⟩ := data.1 l hl (aq_live w rr hr.2.1 hr.2.1)
  obtain ⟨y,qy⟩ := data.1 q (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1)
  have ao := (src.2.1 r hr).2 cut r a (cd_self w hr.1) ra
  have iu := (rc_add_zero w ao).mp (an_swap w (bo_prime w src.1 unit path hr ra ru))
  obtain ⟨_,_,_,v,iv,s,hs,zs⟩ :=
    bpy_column w hA hB mask hr cut path (rpow_one w (cd_axis w hr.1)) rr ru lz
  have zj := (ag_rows w am_refl am_refl (am_congr w iv ii am_refl (am_rev iu))).mp zs
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have next : rc_count Q e o x → ∃ y, G q y ∧ Smaller Q e o y o := by
    intro hx
    obtain ⟨t,m,n,pe,gx,yt,zn⟩ := bpy_full w hA hB mask hp keep pg hr cut pp rr path
      (rpow_zero (cd_axis w hp.1)) (rpow_zero (cd_axis w hr.1))
      (am_one_right w (cd_axis w (count_mul w hp.1 hp.1 pp)))
      (am_one_right w (cd_axis w hl)) (am_one_right w (cd_axis w hp.1)) one px qy lz
    have tp := am_congr w pe (am_one_right w (cd_axis w hp.1)) am_refl am_refl
    have gx' : Within Q e o g x := ⟨i,hi,bo_prime w src.1 unit path hp pg px⟩
    obtain ⟨u',_,bx⟩ := cd_mul w hb hx
    have me := within_trans w (be_mono w hx (within_trans w gx' xb)
      (aq_comm w gx (cd_axis w hx)) (aq_comm w bx (cd_axis w hx))) (be_mono w hb xb bx bb)
    obtain ⟨c,hc,nc⟩ := bds_harmonic_add w (show Within Q e o z J from ⟨s,hs,zj⟩) me zn JE
    obtain ⟨d,hd,nd,Nd⟩ := small
    obtain ⟨k,cd⟩ := plus c d
    have nk := fun ko => nd (ro_proper w (roc_nonnegative w hc) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl ko).mp cd)).2
    have nt := (ag_rows w am_refl tp am_refl).mp yt
    have kn := az_rotate w nc cd Nd
    exact ⟨y,qy,k,count_add w hc hd cd,nk,an_swap w (az_difference w kn (zero p).2 (an_swap w nt))⟩
  rcases data.2.1 p x hp.1 hp.2.1 px with hx|⟨c,hc,cx⟩
  · exact .inr (next hx)
  rcases hs_row_cases w c o with co|nc
  · exact .inr (next (rc_null ((rc_add_zero w co).mp (an_swap w cx))))
  exact .inl ⟨c,hc,nc,an_swap w cx⟩

#print axioms bng_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
