import OPGridStep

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

/-- The product exists before choosing either residue reading.
    Its factors are positive because the two points are distinct. -/
theorem op_grid_exists (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : am_mul Q e o m m l) (ll : IntrinsicSum Q l l z) :
    ∃ G s a b, OPGridRun Q e o (OPGridDist Q e o m) l G s ∧
      rc_count Q e o s ∧ (¬ SameRow Q s o) ∧ am_mul Q e o l l a ∧
      rpow_at Q e o z a b ∧ Within Q e o s b := by
  have hl := count_mul w hm hm mm
  have hz := count_add w hl hl ll
  have nz : ¬ SameRow Q z o := fun zo => aq_live w mm nm nm
    (ro_proper w (roc_nonnegative w hl) (roc_nonnegative w hl)
      ((ag_rows w am_refl am_refl zo).mp ll)).1
  have self : ∀ x, Within Q e o x x :=
    fun x => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  suffices ∀ i, rc_count Q e o i → Within Q e o i l →
      ∃ G s a b x, OPGridRun Q e o (OPGridDist Q e o m) i G s ∧
        rc_count Q e o s ∧ (¬ SameRow Q s o) ∧ am_mul Q e o i i a ∧
        rpow_at Q e o z a b ∧ Within Q e o s b ∧ rpow_at Q e o z i x ∧
        ∀ j, rc_count Q e o j → Within Q e o i j → Smaller Q e o j l →
          ∃ u, G j u ∧ rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ Within Q e o u x by
    obtain ⟨G,s,a,b,_,run,hs,ns,ia,za,sb,_⟩ := this l hl (self l)
    exact ⟨G,s,a,b,run,hs,ns,ia,za,sb⟩
  intro i hi
  refine rc_induct hi (fun i => Within Q e o i l →
      ∃ G s a b x, OPGridRun Q e o (OPGridDist Q e o m) i G s ∧
        rc_count Q e o s ∧ (¬ SameRow Q s o) ∧ am_mul Q e o i i a ∧
        rpow_at Q e o z a b ∧ Within Q e o s b ∧ rpow_at Q e o z i x ∧
        ∀ j, rc_count Q e o j → Within Q e o i j → Smaller Q e o j l →
          ∃ u, G j u ∧ rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ Within Q e o u x) ?_ ?_
  · intro i io _
    have ze : rpow_at Q e o z o e := rpow_zero (cd_axis w hz)
    exact ⟨fun _ v => SameRow Q v e,e,o,e,e,fun _ start _ => start i io,count_one w,
      am_one_live w,am_move w (am_zero_right w (cd_axis w (rc_null io))) am_refl (am_rev io)
        am_refl,ze,self e,rpow_move w ze am_refl (am_rev io) am_refl,
      fun _ _ _ _ => ⟨e,am_refl,count_one w,am_one_live w,self e⟩⟩
  intro i j hi ih ij jl
  have hj := rc_succ hi ij
  have weak : Within Q e o i j := ⟨e,count_one w,ij⟩
  obtain ⟨G,s,a,b,x,run,hs,ns,ia,za,sb,zi,all⟩ := ih (within_trans w weak jl)
  obtain ⟨u,hit,hu,nu,ux⟩ := all i hi (self i) (op_grid_lt w hi hl ij jl)
  obtain ⟨c,hc,uu⟩ := cd_mul w hu hu
  obtain ⟨t,ht,sc⟩ := cd_mul w hs hc
  obtain ⟨d,_,jd⟩ := cd_mul w hj hj
  obtain ⟨v,zv,tv⟩ := op_grid_step w hz nz hi ij ia jd zi za hu ux sb uu sc
  obtain ⟨y,_,zx⟩ := cd_mul w hz (op_period_power_count w hz zi)
  refine ⟨_,t,d,v,y,op_grid_append run ij hit uu sc,ht,aq_live w sc ns (aq_live w uu nu nu),
    jd,zv,tv,rpow_succ zi ij zx,?_⟩
  intro k hk jk kl
  obtain ⟨r,kr,hr,nr,rx⟩ := all k hk (within_trans w weak jk) kl
  obtain ⟨g,dist⟩ := op_grid_dist_exists w hm nm hi hk
  obtain ⟨hg,ng,gz⟩ := op_grid_dist_bound w hm mm ll (op_grid_lt w hi hk ij jk) kl dist
  obtain ⟨p,hp,rg⟩ := cd_mul w hr hg
  exact ⟨p,⟨r,g,kr,dist,rg⟩,hp,aq_live w rg nr ng,
    op_mul_limits w (op_period_power_count w hz zi) hg rx gz rg
      (aq_comm w zx (cd_axis w (op_period_power_count w hz zi)))⟩

#print axioms op_grid_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
