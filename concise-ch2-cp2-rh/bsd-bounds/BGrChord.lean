import BGrWindow

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f a b c d g h k u v x y : X}

/-- A lower bound on the signed entries controls the possible fall
    from a nonnegative initial slope or rise to a nonpositive final
    slope. Each scan costs one factor of the window length. -/
theorem bgr_chord (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (rk : Aligned Q e k)
    (ha : rc_count Q e o a) (hd : rc_count Q e o d) (ad : IntrinsicSum Q a d b)
    (hc : rc_count Q e o c) (cd : am_mul Q e o c d g) (gd : am_mul Q e o g d h)
    (low : ∀ i f z, rc_count Q e o i → Smaller Q e o a i → Within Q e o i b →
      G i f → am_mul Q e o k f z → ∀ z₁, IntrinsicSum Q z c z₁ → Within Q e o o z₁)
    (left : BOTotal Q e o G a u) (right : BOTotal Q e o G b v)
    (ku : am_mul Q e o k u x) (kv : am_mul Q e o k v y) :
    (∀ p s, BOScan Q e o G o a p → am_mul Q e o k p s → Within Q e o o s →
      ∀ t, IntrinsicSum Q y h t → Within Q e o x t) ∧
    (∀ p s, BOScan Q e o G o b p → am_mul Q e o k p s → Within Q e o s o →
      ∀ t, IntrinsicSum Q x h t → Within Q e o y t) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have total := bgr_window w (bo_sum_data w data) rk (count_mul w hc hd cd)
    ha hd ad left right ku kv gd
  constructor
  · intro p s ap kp os
    refine total.2 ?_
    rintro i q z hi ⟨l,hl,_,al⟩ ib iq kq z₁ zg
    obtain ⟨m,_,cl⟩ := cd_mul w hc hl
    obtain ⟨n,zm⟩ := plus z m
    have mg := be_mono w hc (be_skip w (an_swap w al) (an_swap w ad) ib) cl cd
    have sn := (bgr_window w data rk hc ha hl al ap iq kp kq cl).2
      (fun j f r hj aj ji => low j f r hj aj (within_trans w ji ib)) n zm
    exact within_trans w (within_trans w os sn) (bds_harmonic_add w (bo_inside w) mg zm zg)
  intro p s bp kp so
  refine total.1 ?_
  rintro i q z hi ⟨l,hl,nl,al⟩ ⟨r,hr,ir⟩ iq kq
  have step : ∀ j, Smaller Q e o i j → Smaller Q e o a j := by
    rintro j ⟨v,hv,_,iv⟩
    obtain ⟨t,lv⟩ := plus l v
    exact ⟨t,count_add w hl hv lv,fun to' => nl
      (ro_proper w (roc_nonnegative w hl) (roc_nonnegative w hv)
        ((ag_rows w am_refl am_refl to').mp lv)).1,az_rotate w al lv iv⟩
  obtain ⟨m,_,cr⟩ := cd_mul w hc hr
  obtain ⟨n,sm⟩ := plus s m
  have mg := be_mono w hc ⟨l,hl,az_difference w ir ad al⟩ cr cd
  have zn := (bgr_window w data rk hc hi hr ir iq bp kq kp cr).2
    (fun j f z' hj ij => low j f z' hj (step j ij)) n sm
  exact within_trans w zn (bds_harmonic_add w so mg sm
    (grp.reversible.toProbeSum.zero (ra_origin w) g).1)

#print axioms bgr_chord
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
