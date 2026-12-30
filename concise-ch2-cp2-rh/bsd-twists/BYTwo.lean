import BYCritical

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i j n q r t x y : X}

/-- At two, squaring the ordinate preserves its remainder, so a cell
    answers exactly when its ordinate is the remainder of x³+c. -/
theorem by_digit (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e n)
    (hy : rc_count Q e o y) (yn : Smaller Q e o y n)
    (xxx : hs_cube Q e o x a) (ac : IntrinsicSum Q a c b)
    (left : CountDivision Q e o n b i r) (cell : BQCell Q e o n t x y) :
    BQHit Q e o n c t ↔ SameRow Q r y := by
  have hn := rc_succ (count_one w) two
  have small : CountDivision Q e o n y o y :=
    ⟨rc_null am_refl,hy,yn,o,am_zero_right w (cd_axis w hn),
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1⟩
  obtain ⟨z,_,yy⟩ := cd_mul w hy hy
  obtain ⟨_,_,_,first,last⟩ := by_idempotent w two hy yy
  have right := residue_move w last (residue_unique w hn first small).2
  exact (bq_hit w hn cell).trans (bq_reduce w hn xxx ac yy left right)

/-- The two remainders of c and c+1 are exchanged when c is odd.
    This moves the hits from the outer cells to the middle cells,
    keeping the affine count at two and the projective count at three. -/
theorem by_two (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (hc : rc_count Q e o c) :
    BQCount Q e o n c q := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have plus := grp.reversible.toProbeSum.total
  have ho : rc_count Q e o o := rc_null am_refl
  have he := count_one w
  have hn := rc_succ he two
  have ne := an_swap w en
  have qe := (rc_add_step w two ne).mp ((ri_double w two).mp nn)
  have on' : Smaller Q e o o n := ⟨n,hn,ri_two_live w two,(zero n).1⟩
  have en' : Smaller Q e o e n := ⟨e,he,am_one_live w,two⟩
  have z := am_zero_right w (cd_axis w hn)
  have one := am_one_right w (cd_axis w hn)
  have a : BQCell Q e o n e o o := ⟨o,(zero e).1,ho,ho,on',o,z,(zero o).1⟩
  have b : BQCell Q e o n n e o := ⟨e,two,ho,he,en',o,z,(zero e).1⟩
  have d : BQCell Q e o n q o e := ⟨n,ne,he,ho,on',n,one,(zero n).2⟩
  have f' : BQCell Q e o n j e e := ⟨q,qe,he,he,en',n,one,ne⟩
  have zzz : hs_cube Q e o o o := ⟨o,am_zero_left,am_zero_left⟩
  have eee : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  have start : CountRead Q e o (BQHit Q e o n c) o o o :=
    count_read_start am_refl am_refl am_refl
  obtain ⟨m,ec⟩ := plus e c
  obtain ⟨i,r,div⟩ := residue_exists w hc hn (ri_two_live w two)
  obtain ⟨v,hv,nv,rv⟩ := div.2.2.1
  obtain ⟨u,hu,uv⟩ := (rc_cases hv).resolve_left nv
  obtain ⟨_,ru⟩ := plus r u
  have eq := rc_injective w (defect_assoc w ru uv rv) two am_refl
  rcases count_partition w div.2.1 hu ((ag_rows w am_refl am_refl eq).mp ru)
    with ⟨ro,_⟩|⟨re,_⟩
  · have left := residue_move w div ro
    obtain ⟨l,ni,lo⟩ := left.2.2.2
    have right : CountDivision Q e o n m i e :=
      ⟨div.1,he,en',c,am_move w ni am_refl am_refl ((rc_add_zero w am_refl).mp lo),an_swap w ec⟩
    have yes := (by_digit w two ho on' zzz (zero c).1 left a).mpr am_refl
    have no₁ := (by_digit w two ho on' eee ec right b).mp
    have no₂ := (by_digit w two he en' zzz (zero c).1 left d).mp
    have last := (by_digit w two he en' eee ec right f').mpr am_refl
    have first := count_read_next ho start (zero e).1 (.inl ⟨yes,(zero e).1,(zero e).1⟩)
    have next₁ := count_read_next he first two
      (.inr ⟨fun h => am_one_live w (no₁ h),am_refl,am_refl⟩)
    have next₂ := count_read_next hn next₁ ne
      (.inr ⟨fun h => am_one_live w (am_rev (no₂ h)),am_refl,am_refl⟩)
    obtain ⟨s,ej⟩ := plus e j
    exact ⟨j,n,s,nn,count_read_next (rc_succ hn ne) next₂ qe (.inl ⟨last,two,ej⟩),ne⟩
  have left := residue_move w div re
  obtain ⟨l,ni,le⟩ := left.2.2.2
  obtain ⟨k,ie⟩ := plus i e
  have hk := rc_succ div.1 ie
  obtain ⟨z',_,nk⟩ := cd_mul w hn hk
  have zm := grp.single (ag_distrib w ie ni one nk) (az_rotate w le two (an_swap w ec))
  have right : CountDivision Q e o n m k o :=
    ⟨hk,ho,on',m,am_move w nk am_refl am_refl zm,(zero m).2⟩
  have no₁ := (by_digit w two ho on' zzz (zero c).1 left a).mp
  have yes := (by_digit w two ho on' eee ec right b).mpr am_refl
  have next := (by_digit w two he en' zzz (zero c).1 left d).mpr am_refl
  have no₂ := (by_digit w two he en' eee ec right f').mp
  have first := count_read_next ho start (zero e).1
    (.inr ⟨fun h => am_one_live w (no₁ h),am_refl,am_refl⟩)
  have next₁ := count_read_next he first two (.inl ⟨yes,(zero e).1,(zero n).1⟩)
  obtain ⟨s,nq⟩ := plus n q
  have next₂ := count_read_next hn next₁ ne (.inl ⟨next,two,nq⟩)
  exact ⟨j,n,s,nn,count_read_next (rc_succ hn ne) next₂ qe
    (.inr ⟨fun h => am_one_live w (am_rev (no₂ h)),am_refl,am_refl⟩),ne⟩

#print axioms by_digit
#print axioms by_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
