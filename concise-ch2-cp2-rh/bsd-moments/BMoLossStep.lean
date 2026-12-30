import BMoLossSquare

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
variable {F G H W : X → X → Prop}

/-- At this magnification the signed total is at most
    minus the endpoint square at every sufficiently late count. -/
def BMoLossAt (Q : X → X → Prop) (e o k : X) (F : X → X → Prop) : Prop :=
  ∃ b, rc_count Q e o b ∧
    ∀ n x y z v, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      BOTotal Q e o F n x → am_mul Q e o k x y → am_mul Q e o n n z →
      IntrinsicSum Q y z v → Within Q e o v o

def BMoLoss (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BMoLossAt Q e o k F

theorem bmo_loss_live (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (aa : IntrinsicSum Q a a b) : ¬ SameRow Q b o :=
  fun bo => na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w ha)
    ((ag_rows w am_refl am_refl bo).mp aa)).1

/-- Testing at twice the magnification separates the two inequalities. -/
theorem bmo_loss_not (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (loss : BMoLoss Q e o F) : ¬ BOThin Q e o F := by
  intro thin
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨k,hk,nk,b,hb,low⟩ := loss
  obtain ⟨j,kk⟩ := plus k k
  have hj := count_add w hk hk kk
  obtain ⟨c,hc,high⟩ := thin j hj (bmo_loss_live w hk nk kk)
  obtain ⟨l,hl,after⟩ := bb_middle_after w hb hc
  obtain ⟨n,ln⟩ := plus l e
  have hn := rc_succ hl ln
  have nn := roc_live w hl ln
  obtain ⟨bn,cn,_⟩ := after n ⟨e,count_one w,ln⟩
  obtain ⟨x,read⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨y,kx,_⟩ := am_total w (cd_axis w hk) x
  obtain ⟨t,jx,_⟩ := am_total w (cd_axis w hj) x
  obtain ⟨z,hz,sq⟩ := cd_mul w hn hn
  obtain ⟨v,yz⟩ := plus y z
  have vo := low n x y z v hn nn bn read kx sq yz
  obtain ⟨d,td⟩ := grp.reversible.onto t o
  have dz := bk_upper w (be_neg w td (high n x t z hn nn cn read jx sq))
  obtain ⟨a,zz⟩ := plus z z
  obtain ⟨u,vv⟩ := plus v v
  have ta := bp_grid w yz yz vv (ad_right w grp kk kx kx jx) zz
  have ad := bmo_loss_cancel w (an_swap w ta) (an_swap w td)
    (bds_harmonic_add w vo vo vv (grp.reversible.toProbeSum.zero (ra_origin w) o).1)
  exact read_no_back w ⟨z,hz,aq_live w sq nn nn,zz⟩ (within_trans w ad dz)

/-- A pointwise decomposition is preserved by the divisor scan. -/
theorem bmo_loss_div (w : rw_marked Q e o f M D P)
    (keep : BOData Q e o F) (rest : BOData Q e o G)
    (add : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → IntrinsicSum Q x y z)
    (left : BODiv Q e o F n a) (right : BODiv Q e o G n b)
    (full : BODiv Q e o H n c) : IntrinsicSum Q a b c :=
  bsp_diff_scan (F := H) w rest keep
    (fun n z y x hn nn nz ny nx => add n x y z hn nn nx ny nz) full right left

theorem bmo_loss_totals (w : rw_marked Q e o f M D P)
    (keep : BOData Q e o F) (rest : BOData Q e o G) (data : BOData Q e o H)
    (add : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → IntrinsicSum Q x y z)
    (left : BOTotal Q e o (BODiv Q e o F) n a)
    (right : BOTotal Q e o (BODiv Q e o G) n b)
    (full : BOTotal Q e o (BODiv Q e o H) n c) : IntrinsicSum Q a b c := by
  have aux := bo_repeat_data w rest
  have out := bo_repeat_data w data
  exact bk_sum (F := BOScan Q e o (BODiv Q e o F) o) w
    (bo_sum_data w aux) (bo_sum_data w out) (fun _ _ _ _ _ _ =>
      bk_sum (F := BODiv Q e o F) w aux out (fun _ _ _ _ _ _ =>
        bmo_loss_div w keep rest add)) left right full

/-- Hold the multiplier k = 8d fixed. The next sum of the removed
    part is at least twice the allowed size after magnification.
    The remainder must supply at least one square of the other sign. -/
theorem bmo_loss_step (w : rw_marked Q e o f M D P)
    (keep : BOData Q e o F) (rest : BOData Q e o G) (data : BOData Q e o H)
    (add : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → IntrinsicSum Q x y z)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (di : F d i) (ni : ¬ SameRow Q i o)
    (dd : IntrinsicSum Q d d l) (ll : IntrinsicSum Q l l j) (jj : IntrinsicSum Q j j k)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (thin : BOThin Q e o (BODiv Q e o H)) : BMoLossAt Q e o k (BODiv Q e o G) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hl := count_add w hd hd dd
  have hj := count_add w hl hl ll
  obtain ⟨c,hc,small⟩ := thin k hk nk
  obtain ⟨b,hb,after⟩ := bb_middle_after w hj hc
  refine ⟨b,hb,?_⟩
  intro n x y z v hn nn bn right kx sq yz
  obtain ⟨jn,cn,_⟩ := after n bn
  obtain ⟨a,left⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w keep)) (rc_null am_refl) hn
  obtain ⟨t,full⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w data)) (rc_null am_refl) hn
  obtain ⟨m,ja,_⟩ := am_total w (cd_axis w hj) a
  obtain ⟨u,ka,_⟩ := am_total w (cd_axis w hk) a
  obtain ⟨r,kt,_⟩ := am_total w (cd_axis w hk) t
  have zm := bmo_loss_square w keep pos hd nd di ni dd ll hn jn left sq ja
  obtain ⟨p,zz⟩ := plus z z
  have pu := bds_harmonic_add w zm zm zz (ad_right w grp jj ja ja ka)
  have uy := ag_distrib w (bmo_loss_totals w keep rest data add left right full) ka kx kt
  have rz := bk_upper w (small n t r z hn nn cn full kt sq)
  obtain ⟨q,vz⟩ := plus v z
  exact bmo_loss_cancel w vz (grp.reversible.toProbeSum.zero (ra_origin w) z).1
    (within_trans w (bds_harmonic_add w (bo_inside w) pu (az_rotate w yz zz vz)
      (an_swap w uy)) rz)

#print axioms BMoLossAt
#print axioms BMoLoss
#print axioms bmo_loss_live
#print axioms bmo_loss_not
#print axioms bmo_loss_div
#print axioms bmo_loss_totals
#print axioms bmo_loss_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
