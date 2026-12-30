import BSzCoverParts

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f t s : X} {F G W : X → X → Prop}

/-- A nonnegative response equal to zero or one on every row. -/
theorem bsz_cover_rough (w : rw_marked Q e o f M D P) {n y : X}
    (ny : BSpRough Q e o t (BAOnes Q e) n y) : rc_count Q e o y := by
  rcases ny with ⟨_,yo⟩|⟨_,ye⟩
  · exact rc_null yo
  exact count_move w (count_one w) (am_rev ye)

/-- At the first layer only the unit can stop. It survives every cut. -/
theorem bsz_cover_first (w : rw_marked Q e o f M D P) :
    BSzFlat Q e o (BSzKeep Q e o (BAOnes Q e) (BAOnes Q e)) := by
  intro k hk
  obtain ⟨t,ht,nt,_,small⟩ := bds_sparse w hk (count_one w)
  have src := bsz_keep w (ba_ones w) (ba_ones w)
  have rough := bsp_rough_data w (ba_ones w) ht nt
  refine ⟨t,ht,?_⟩
  intro n u v hn tn scan ku
  obtain ⟨y,read⟩ := bo_exists w rough (rc_null am_refl) hn
  obtain ⟨z,ky,_⟩ := am_total w (cd_axis w hk) y
  refine within_trans w (be_mono w hk (bsz_scan_le w src rough ?_ scan read) ku ky)
    (small n y z hn tn read ky)
  rintro m a b hm nm (⟨stop,ae⟩|⟨_,ao⟩) mb
  · have be := rough.2.2 m e b e hm nm (bsz_first w hm nm stop) mb
      (bsp_rough_one w ht nt am_refl)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ae (am_rev be))⟩
  exact ⟨b,bsz_cover_rough w mb,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩

/-- A stopped row either avoids the chosen primes or contributes to
    the earlier layer at one of their strides. Compare the scans of
    these two parts at twice the requested magnification. -/
theorem bsz_cover_step (w : rw_marked Q e o f M D P)
    (path : BInStack Q e o (BAOnes Q e) s W)
    (old : BSzFlat Q e o (BSzKeep Q e o W (BAOnes Q e))) :
    BSzFlat Q e o (BSzKeep Q e o (BInPass Q e o W) (BAOnes Q e)) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have data := (bin_layer w (ba_ones w) path).2
  have src := bsz_keep w (bin_data w data) (ba_ones w)
  intro k hk
  obtain ⟨j,kk⟩ := plus k k
  have hj := count_add w hk hk kk
  obtain ⟨t,ht,nt,_,small⟩ := bds_sparse w hj (count_one w)
  have rough := bsp_rough_data w (ba_ones w) ht nt
  obtain ⟨G,aux,flat,covers⟩ := bsz_cover_parts w path old ht nt
  obtain ⟨H,out,add⟩ := bsz_cover_sum w rough aux
  have le : ∀ n a z, rc_count Q e o n → ¬ SameRow Q n o →
      BSzKeep Q e o (BInPass Q e o W) (BAOnes Q e) n a → H n z → Within Q e o a z := by
    intro n a z hn nn na nz
    obtain ⟨x,nx⟩ := rough.1 n hn nn
    obtain ⟨y,ny⟩ := aux.1 n hn nn
    have hx := bsz_cover_rough w nx
    obtain ⟨hy,hit⟩ := covers n y hn nn ny
    have xy := add n x y z hn nn nx ny nz
    rcases na with ⟨stop,ae⟩|⟨_,ao⟩
    · refine within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ae⟩ ?_
      rcases nx with ⟨bad,_⟩|⟨_,xe⟩
      · exact within_trans w (hit stop bad) ⟨x,hx,an_swap w xy⟩
      exact ⟨y,hy,(ag_rows w xe am_refl am_refl).mp xy⟩
    exact ⟨z,count_add w hx hy xy,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩
  obtain ⟨c,hc,bound⟩ := flat j hj
  obtain ⟨d,tc⟩ := plus t c
  refine ⟨d,count_add w ht hc tc,?_⟩
  intro n u v hn dn scan ku
  obtain ⟨x,left⟩ := bo_exists w rough (rc_null am_refl) hn
  obtain ⟨y,right⟩ := bo_exists w aux (rc_null am_refl) hn
  obtain ⟨z,both⟩ := bo_exists w out (rc_null am_refl) hn
  have xy := bk_sum w aux out add left right both
  have uz := bsz_scan_le w src out le scan both
  have hu := (bsz_flat_mono w src (bsz_cover_pos w) hn hn (bo_inside w) scan scan).1
  obtain ⟨a,jx,_⟩ := am_total w (cd_axis w hj) x
  obtain ⟨b,jy,_⟩ := am_total w (cd_axis w hj) y
  obtain ⟨l,jz,_⟩ := am_total w (cd_axis w hj) z
  obtain ⟨r,ju,_⟩ := am_total w (cd_axis w hj) u
  obtain ⟨m,nn⟩ := plus n n
  obtain ⟨p,two⟩ := plus e e
  exact be_order w (rc_succ (count_one w) two) (ri_two_live w two) (count_mul w hk hu ku) hn
    ((ri_double w two).mpr (ad_right w (an_group w) kk ku ku ju)) ((ri_double w two).mpr nn)
    (within_trans w (be_mono w hj uz ju jz)
      (bds_harmonic_add w (small n x a hn (within_trans w ⟨c,hc,tc⟩ dn) left jx)
        (bound n y b hn (within_trans w ⟨t,ht,an_swap w tc⟩ dn) right jy)
        (ag_distrib w xy jx jy jz) nn))

/-- At every fixed depth the indicator of a blank proper-divisor
    scan has vanishing relative first total. -/
theorem bsz_cover (w : rw_marked Q e o f M D P)
    (path : BInStack Q e o (BAOnes Q e) s W) :
    BSzFlat Q e o (BSzKeep Q e o W (BAOnes Q e)) := by
  refine (path (fun i G => BInStack Q e o (BAOnes Q e) i G ∧
    BSzFlat Q e o (BSzKeep Q e o G (BAOnes Q e))) ?_ ?_).2
  · exact fun _ io => ⟨bin_begin io,bsz_cover_first w⟩
  exact fun _ _ _ prev ij => ⟨bin_more prev.1 ij,bsz_cover_step w prev.1 prev.2⟩

#print axioms bsz_cover_rough
#print axioms bsz_cover_first
#print axioms bsz_cover_step
#print axioms bsz_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
