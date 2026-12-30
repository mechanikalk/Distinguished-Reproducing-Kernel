import BInReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n m p x y : X} {F G H : X → X → Prop}

/-- The first running total, at every count magnification, eventually lies
    below its endpoint. -/
def BSzFlat (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ∃ c, rc_count Q e o c ∧
    ∀ n u v, rc_count Q e o n → Within Q e o c n →
      BOScan Q e o F o n u → am_mul Q e o k u v → Within Q e o v n

/-- A scan of counts grows with its endpoint. -/
theorem bsz_flat_mono (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (nonneg : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (hn : rc_count Q e o n) (hm : rc_count Q e o m) (nm : Within Q e o n m)
    (l : BOScan Q e o F o n x) (r : BOScan Q e o F o m y) :
    rc_count Q e o x ∧ Within Q e o x y := by
  constructor
  · refine l (fun _ u => rc_count Q e o u) (fun _ _ _ uo => rc_null uo) ?_
    rintro a b u v ha hu ab (⟨_,s,hit,us⟩|⟨_,uv⟩)
    · exact count_add w hu (nonneg b s (rc_succ ha ab) (roc_live w ha ab) hit) us
    exact count_move w hu uv
  refine rc_induct hm (fun b => ∀ v, Within Q e o n b → BOScan Q e o F o b v →
    Within Q e o x v) ?_ ?_ y nm r
  · rintro b bo v ⟨d,hd,nd⟩ scan
    have no := (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl bo).mp nd)).1
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (bk_empty w no l) (am_rev (bk_empty w bo scan)))⟩
  intro a b ha ih ab v nb scan
  rcases hs_row_cases w n b with eq|ne
  · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (bo_prefix w am_refl
      (fun i j u v hi ni _ => data.2.2 i j u v hi ni) l scan eq)⟩
  obtain ⟨u,prev⟩ := bo_exists w data (rc_null am_refl) ha
  obtain ⟨s,hit⟩ := data.1 b (rc_succ ha ab) (roc_live w ha ab)
  exact within_trans w (ih u (bqh_back w ab nb ne) prev)
    ⟨s,nonneg b s (rc_succ ha ab) (roc_live w ha ab) hit,bk_next w data ha ab prev hit scan⟩

/-- Bound every summand of the second scan by the last first scan.
    Its magnification is eventually bounded by the square of the endpoint. -/
theorem bsz_flat_thin (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (nonneg : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (flat : BSzFlat Q e o F) : BOThin Q e o F := by
  intro k hk _
  obtain ⟨c,hc,done⟩ := flat k hk
  refine ⟨c,hc,?_⟩
  intro n u v r hn _ cn total ku sq
  obtain ⟨x,nx⟩ := bo_exists w data (rc_null am_refl) hn
  have hx := (bsz_flat_mono w data nonneg hn hn (bo_inside w) nx nx).1
  have bound : rc_count Q e o u ∧ ∀ l, am_mul Q e o n x l → Within Q e o u l := by
    refine total (fun a b => Within Q e o a n → rc_count Q e o b ∧
      ∀ l, am_mul Q e o a x l → Within Q e o b l) ?_ ?_ (bo_inside w)
    · intro a b ao bo _
      exact ⟨rc_null bo,fun l ax => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
        (am_trans bo (am_rev ((am_zero w ax).mpr (.inl ao))))⟩⟩
    intro a b s t ha ih ab step bn
    have hb := rc_succ ha ab
    obtain ⟨_,y,by',sy⟩ := step.resolve_right (fun bad => bad.1 (cd_zero w hb am_refl))
    obtain ⟨hy,yx⟩ := bsz_flat_mono w data nonneg hb hn bn by' nx
    obtain ⟨hs,prev⟩ := ih (within_trans w ⟨e,count_one w,ab⟩ bn)
    refine ⟨count_add w hs hy sy,?_⟩
    intro l bx
    obtain ⟨j,_,ax⟩ := cd_mul w ha hx
    exact bds_harmonic_add w (prev j ax) yx sy (ad_right w (an_group w) ab ax am_one_left bx)
  obtain ⟨j,hj,kx⟩ := cd_mul w hk hx
  obtain ⟨l,_,nl⟩ := cd_mul w hn hx
  obtain ⟨b,_,nb⟩ := cd_mul w hn hj
  exact ⟨v,count_mul w hk bound.1 ku,within_trans w
    (be_mono w hk (bound.2 l nl) ku (packet_commute w nl kx nb))
    (be_mono w hn (done n x j hn cn nx kx) nb sq),.inl am_refl⟩

/-- At twice the magnification each of the two scans is bounded by n.
    Their sum at the original magnification is therefore bounded by n. -/
theorem bsz_flat_add (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (aux : BOData Q e o G)
    (old : BSzFlat Q e o F) (more : BSzFlat Q e o G)
    (rel : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → IntrinsicSum Q x y z) : BSzFlat Q e o H := by
  intro k hk
  have grp := (an_group w).reversible.toProbeSum
  obtain ⟨j,kk⟩ := grp.total k k
  have hj := count_add w hk hk kk
  obtain ⟨c,hc,early⟩ := old j hj
  obtain ⟨d,hd,late⟩ := more j hj
  obtain ⟨l,cl⟩ := grp.total c d
  refine ⟨l,count_add w hc hd cl,?_⟩
  intro n u v hn ln scan ku
  obtain ⟨x,nx⟩ := bo_exists w src (rc_null am_refl) hn
  obtain ⟨y,ny⟩ := bo_exists w aux (rc_null am_refl) hn
  have xy := bsp_diff_scan (F := H) w aux src
    (fun n z y x hn nn hz gy fx => rel n x y z hn nn fx gy hz) scan ny nx
  have hu := whole_add w (bo_signed w src nx) (bo_signed w aux ny) xy
  rcases whole_mul w (.inl hk) hu ku with hv|⟨q,hq,qv⟩
  · obtain ⟨a,jx,_⟩ := am_total w (cd_axis w hj) x
    obtain ⟨b,jy,_⟩ := am_total w (cd_axis w hj) y
    obtain ⟨t,ju,_⟩ := am_total w (cd_axis w hj) u
    obtain ⟨r,nn⟩ := grp.total n n
    obtain ⟨p,two⟩ := grp.total e e
    exact be_order w (rc_succ (count_one w) two) (ri_two_live w two) hv hn
      ((ri_double w two).mpr (ad_right w (an_group w) kk ku ku ju)) ((ri_double w two).mpr nn)
      (bds_harmonic_add w (early n x a hn (within_trans w ⟨d,hd,cl⟩ ln) nx jx)
        (late n y b hn (within_trans w ⟨c,hc,an_swap w cl⟩ ln) ny jy)
        (ag_distrib w xy jx jy ju) nn)
  exact within_trans w ⟨q,hq,an_swap w qv⟩ ⟨n,hn,(grp.zero (ra_origin w) n).1⟩

/-- With positive spacing p, the scan up to n is bounded by the scan up
    to p n, which reads exactly the original terms up to n. -/
theorem bsz_flat_space (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (nonneg : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (flat : BSzFlat Q e o F) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) :
    BSzFlat Q e o (BKStride Q e o F p) := by
  have spaced := bk_stride w data hp np
  have pos : ∀ a b, rc_count Q e o a → ¬ SameRow Q a o →
      BKStride Q e o F p a b → rc_count Q e o b := by
    rintro a b _ na (⟨d,hd,pd,db⟩|⟨_,bo⟩)
    · exact nonneg d b hd (fun eq => na ((am_zero w pd).mpr (.inr eq))) db
    exact rc_null bo
  intro k hk
  obtain ⟨c,hc,done⟩ := flat k hk
  refine ⟨c,hc,?_⟩
  intro n u v hn cn scan ku
  obtain ⟨m,hm,pn⟩ := cd_mul w hp hn
  obtain ⟨y,read⟩ := bo_exists w spaced (rc_null am_refl) hm
  have nm := be_mono w hn (be_pos w hp np) (am_one_right w (cd_axis w hn))
    (aq_comm w pn (cd_axis w hn))
  obtain ⟨z,ky,_⟩ := am_total w (cd_axis w hk) y
  exact within_trans w (be_mono w hk (bsz_flat_mono w spaced pos hn hm nm scan read).2 ku ky)
    (done n y z hn cn (bds_stride w data hp np hn pn read) ky)

#print axioms BSzFlat
#print axioms bsz_flat_mono
#print axioms bsz_flat_thin
#print axioms bsz_flat_add
#print axioms bsz_flat_space
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
