import BCuReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f b g i m n q t u v : X}

/-- At a multiple of the spacing the first scan ends exactly at the quotient. -/
theorem bds_stride (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (hq : rc_count Q e o q) (iq : am_mul Q e o i q n)
    (l : BOScan Q e o (BKStride Q e o F i) o n u) : BOScan Q e o F o q u := by
  have src := bk_stride w data hi ni
  have hn := count_mul w hi hq iq
  obtain ⟨_,total⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,div,_,_,_,_,_,first,stride,_⟩ :=
    bk_interpolate w data hi ni hn total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have hit : CountDivision Q e o i n q o :=
    ⟨hq,rc_null am_refl,⟨i,hi,ni,(zero i).1⟩,n,iq,(zero n).2⟩
  obtain ⟨z,read⟩ := bo_exists w data (rc_null am_refl) hq
  have same := bo_prefix w am_refl (fun a b x y ha na _ => data.2.2 a b x y ha na)
    read first (residue_unique w hi hit div).1
  exact ba_fold_move w read (am_trans same (bk_same w src stride l))

/-- A nonblank entry at spacing i has m = i d with d avoiding t.
    Since i divides t the entire common divisor of m and t is i. -/
theorem bds_pack_hit (w : rw_marked Q e o f M D P)
    (nt : ¬ SameRow Q t o) (gcd : CountGCD Q e o m t g)
    (hi : rc_count Q e o i) (it : CountDvd Q e o i t)
    (hit : BKStride Q e o (BSpRough Q e o t (BAOnes Q e)) i m v)
    (nv : ¬ SameRow Q v o) : SameRow Q v e ∧ SameRow Q g i := by
  obtain ⟨d,hd,prod,entry⟩ := hit.resolve_right (fun no => nv no.2)
  obtain ⟨clean,ve⟩ := entry.resolve_left (fun cut => nv cut.2)
  have cop : CountCoprime Q e o g d := by
    intro a ha ag ad
    obtain ⟨r,_,ar⟩ := cd_trans w ag gcd.2.2.1
    have na := fun ao => nt ((am_zero w ar).mpr (.inl ao))
    refine (hs_row_cases w a e).resolve_right ?_
    intro ne
    obtain ⟨p,hp,pa⟩ := count_prime_factor w ha na ne
    exact clean p hp (cd_trans w pa ad) (cd_trans w (cd_trans w pa ag) gcd.2.2.1)
  have gi := bf_count_cancel w gcd.1 hd hi cop (aq_comm w prod (cd_axis w hd)) gcd.2.1
  exact ⟨ve,cd_antisymm w gi (count_greatest w gcd hi ⟨d,hd,prod⟩ it)⟩

/-- After the unit is seen, the unique possible spacing is already
    in the scanned prefix. Hence the column contains at most one unit. -/
theorem bds_pack_column (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (cover : BACovers Q e o b t)
    (hm : rc_count Q e o m)
    (l : BOScan Q e o (fun i z => BKStride Q e o (BSpRough Q e o t (BAOnes Q e)) i m z)
      o b u) : SameRow Q u o ∨ SameRow Q u e := by
  obtain ⟨g,gcd⟩ := count_gcd w hm ht
  have result : SameRow Q u o ∨ (SameRow Q u e ∧ Within Q e o g b) := by
    refine l (fun i y => Within Q e o i b →
      SameRow Q y o ∨ (SameRow Q y e ∧ Within Q e o g i))
      (fun _ _ _ yo _ => .inl yo) ?_ (bo_inside w)
    intro a i x y ha ih ai step ib
    have hi := rc_succ ha ai
    have ab : Within Q e o a i := ⟨e,count_one w,ai⟩
    have prev := ih (within_trans w ab ib)
    obtain ⟨_,z,hit,xz⟩ := step.resolve_right (fun no => no.1 (cd_zero w hi am_refl))
    rcases hs_row_cases w z o with zo|nz
    · have yx := am_rev ((rc_add_zero w zo).mp xz)
      rcases prev with xo|⟨xe,ga⟩
      · exact .inl (am_trans yx xo)
      exact .inr ⟨am_trans yx xe,within_trans w ga ab⟩
    obtain ⟨ze,gi⟩ := bds_pack_hit w nt gcd hi (cover i hi (roc_live w ha ai) ib) hit nz
    have xo := prev.resolve_right (fun old => read_no_back w
      ⟨e,count_one w,am_one_live w,(ag_rows w am_refl am_refl (am_rev gi)).mp ai⟩ old.2)
    exact .inr ⟨am_trans (am_rev ((rc_add_zero w xo).mp (an_swap w xz))) ze,
      o,rc_null am_refl,(rc_add_zero w am_refl).mpr gi⟩
  exact result.elim (fun h => .inl h) (fun h => .inr h.1)

/-- Exchange the scans so that each input pays for at most one spacing. -/
theorem bds_pack (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hb : rc_count Q e o b)
    (cover : BACovers Q e o b t) (hn : rc_count Q e o n)
    (l : BOScan Q e o (fun i v =>
      BOScan Q e o (BKStride Q e o (BSpRough Q e o t (BAOnes Q e)) i) o n v) o b u) :
    Within Q e o u n := by
  let R := BSpRough Q e o t (BAOnes Q e)
  have data := bsp_rough_data w (ba_ones w) ht nt
  have transposed := bk_scan_data (R':=fun m i z => BKStride Q e o R i m z) w
    (fun _ => bk_column w data) (fun _ => bk_stride w data) hb
  obtain ⟨v,r⟩ := bo_exists w transposed (rc_null am_refl) hn
  have uv := bk_swap (R':=BKStride Q e o R) w
    (fun _ => bk_stride w data) (fun _ => bk_column w data) hb hn l r
  refine within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uv⟩ ?_
  refine r (fun m y => Within Q e o y m) ?_ ?_
  · intro m y mo yo
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans yo (am_rev mo))⟩
  intro a m x y ha ih am step
  have hm := rc_succ ha am
  obtain ⟨_,z,col,xz⟩ := step.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  obtain ⟨d,hd,xd⟩ := ih
  rcases bds_pack_column w ht nt cover hm col with zo|ze
  · have yx := am_rev ((rc_add_zero w zo).mp xz)
    exact within_trans w ⟨d,hd,(ag_rows w (am_rev yx) am_refl am_refl).mp xd⟩
      ⟨e,count_one w,am⟩
  exact ⟨d,hd,bp_swap w xd am ((ag_rows w am_refl ze am_refl).mp xz)⟩

#print axioms bds_stride
#print axioms bds_pack_hit
#print axioms bds_pack_column
#print axioms bds_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
