import BClStop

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

/-- For a nonnegative row, the double sum through 2n contains n
    copies of the first sum through n. -/
theorem bcl_floor (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (hn : rc_count Q e o n) (nn' : IntrinsicSum Q n n m)
    (first : BOScan Q e o G o n x) (sum : BOTotal Q e o G m y)
    (nx : am_mul Q e o n x u) : Within Q e o u y := by
  have hm := count_add w hn hn nn'
  have sums := bo_sum_data w data
  obtain ⟨z,prev⟩ := bo_exists w sums (rc_null am_refl) hn
  obtain ⟨t,last⟩ := bo_exists w data (rc_null am_refl) hm
  have hx := (biv_seen w first (fun _ _ hi ni _ => pos _ _ hi ni)).1
  have ht := (biv_seen w last (fun _ _ hi ni _ => pos _ _ hi ni)).1
  have hz := (biv_seen w prev (fun _ _ _ _ _ read =>
    (biv_seen w read (fun _ _ hi ni _ => pos _ _ hi ni)).1)).1
  obtain ⟨v,_,nt⟩ := cd_mul w hn ht
  obtain ⟨_,_,zs,us,_⟩ := bcn_range w sums hn hn nn' prev sum hx ht nx nt
    (fun _ _ hi _ ni im read => ⟨(bsz_flat_mono w data pos hn hi ni first read).2,
      (bsz_flat_mono w data pos hi hm im read last).2⟩)
  exact within_trans w us ⟨z,hz,an_swap w zs⟩

/-- All first sums in the second scan lie below the last one. -/
theorem bcl_ceiling (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (hn : rc_count Q e o n)
    (first : BOScan Q e o G o n x) (sum : BOTotal Q e o G n y)
    (nx : am_mul Q e o n x u) : Within Q e o y u := by
  have hx := (biv_seen w first (fun _ _ hi ni _ => pos _ _ hi ni)).1
  have start : IntrinsicSum Q o n n := (an_group w).reversible.toProbeSum.zero (ra_origin w) n |>.1
  obtain ⟨z,_,oz,_,zu⟩ := bcn_range w (bo_sum_data w data) (rc_null am_refl) hn start
    (bo_start am_refl am_refl) sum (rc_null am_refl) hx (am_zero_right w (cd_axis w hn)) nx
    (fun _ _ hi _ _ in' scan => by
      obtain ⟨hs,sx⟩ := bsz_flat_mono w data pos hi hn in' scan first
      exact ⟨⟨_,hs,(an_group w).reversible.toProbeSum.zero (ra_origin w) _ |>.1⟩,sx⟩)
  obtain ⟨k,hk,zk⟩ := zu
  exact ⟨k,hk,(ag_rows w ((rc_add_zero w am_refl).mp (an_swap w oz)) am_refl am_refl).mp zk⟩

/-- At m = d n the two bounds fit the same cancelled amount c.
    The scale k times d² pays for the endpoint square and d³
    pays for the full sum of the magnitudes. -/
theorem bcl_bounds (w : rw_marked Q e o f M D P) {K' L' : X}
    (hn : rc_count Q e o n) (hd : rc_count Q e o d) (hk : rc_count Q e o k)
    (hx : rc_count Q e o x)
    (dd : am_mul Q e o d d q) (qk : am_mul Q e o q k K') (dq : am_mul Q e o d q L')
    (dn : am_mul Q e o d n m)
    (kx : am_mul Q e o k x z) (nz : Within Q e o n z)
    (qx : am_mul Q e o q x v) (yv : Within Q e o y v)
    (nx : am_mul Q e o n x a) (ac : Within Q e o a c)
    (my : am_mul Q e o m y b) (lb : Within Q e o l b)
    (sq : am_mul Q e o m m r) (Kc : am_mul Q e o K' c u) (Lc : am_mul Q e o L' c s) :
    Within Q e o r u ∧ Within Q e o l s := by
  have hm := count_mul w hd hn dn
  have hq := count_mul w hd hd dd
  have hK := count_mul w hq hk qk
  have hL := count_mul w hd hq dq
  have ha := count_mul w hn hx nx
  obtain ⟨t,_,mv⟩ := cd_mul w hm (count_mul w hq hx qx)
  have La := aq_quad w dn qx dq nx mv
  have ls := within_trans w lb (within_trans w (be_mono w hm yv my mv) (be_mono w hL ac La Lc))
  obtain ⟨g,hg,nn⟩ := cd_mul w hn hn
  obtain ⟨j,hj,ka⟩ := cd_mul w hk ha
  obtain ⟨i,_,qj⟩ := cd_mul w hq hj
  obtain ⟨r',_,qg⟩ := cd_mul w hq hg
  have gj := be_mono w hn nz nn (packet_commute w kx nx ka)
  have eq := am_congr w sq (rr_square_product w dd nn dn qg) am_refl am_refl
  exact ⟨within_trans w (be_mono w hq gj (am_move w qg am_refl am_refl (am_rev eq)) qj)
    (be_mono w hK ac (am_compose w qk ka qj) Kc),ls⟩

#print axioms bcl_floor
#print axioms bcl_ceiling
#print axioms bcl_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
