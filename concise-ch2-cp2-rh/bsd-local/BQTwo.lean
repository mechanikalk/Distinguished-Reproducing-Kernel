import BQRead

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


/-- On the four cells at two, compatibility reduces to equality.
    Here the cube and square are already fixed at their inputs. -/
theorem bq_diagonal (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n j) (nj : am_mul Q e o n j c)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xn : Smaller Q e o x n) (yn : Smaller Q e o y n)
    (xxx : hs_cube Q e o x x) (yy : am_mul Q e o y y y)
    (cell : BQCell Q e o n t x y) :
    BQHit Q e o n c t ↔ SameRow Q x y := by
  have grp := an_group w
  obtain ⟨b,xc⟩ := grp.reversible.toProbeSum.total x c
  have left : CountDivision Q e o n b j x :=
    ⟨count_mul w hn hn nn,hx,xn,c,nj,an_swap w xc⟩
  have right : CountDivision Q e o n y o y :=
    ⟨rc_null am_refl,hy,yn,o,am_zero_right w (cd_axis w hn),
      (grp.reversible.toProbeSum.zero (ra_origin w) y).1⟩
  exact (bq_hit w hn cell).trans (bq_reduce w hn xxx xc yy left right)

/-- The first and last cells answer, the middle two fail.
    The affine count is two, and the projective count is three. -/
theorem bq_two (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (cube : hs_cube Q e o n c) :
    BQCount Q e o n c q := by
  obtain ⟨k,nk,kc⟩ := cube
  have nj := am_move w kc am_refl (am_congr w nk nn am_refl am_refl) am_refl
  have hn := rc_succ (count_one w) two
  have ne := an_swap w en
  have qe := (rc_add_step w two ne).mp ((ri_double w two).mp nn)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ho : rc_count Q e o o := rc_null am_refl
  have he := count_one w
  have on' : Smaller Q e o o n := ⟨n,hn,roc_live w he two,(zero n).1⟩
  have en' : Smaller Q e o e n := ⟨e,he,am_one_live w,two⟩
  have z := am_zero_right w (cd_axis w hn)
  have one := am_one_right w (cd_axis w hn)
  have a : BQCell Q e o n e o o := ⟨o,(zero e).1,ho,ho,on',o,z,(zero o).1⟩
  have b : BQCell Q e o n n e o := ⟨e,two,ho,he,en',o,z,(zero e).1⟩
  have d : BQCell Q e o n q o e := ⟨n,ne,he,ho,on',n,one,(zero n).2⟩
  have f' : BQCell Q e o n j e e := ⟨q,qe,he,he,en',n,one,ne⟩
  have zzz : hs_cube Q e o o o := ⟨o,am_zero_left,am_zero_left⟩
  have eee : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  have yes := (bq_diagonal w hn nn nj ho ho on' on' zzz am_zero_left a).mpr am_refl
  have no₁ := (bq_diagonal w hn nn nj he ho en' on' eee am_zero_left b).mp
  have no₂ := (bq_diagonal w hn nn nj ho he on' en' zzz am_one_left d).mp
  have last := (bq_diagonal w hn nn nj he he en' en' eee am_one_left f').mpr am_refl
  have start : CountRead Q e o (BQHit Q e o n c) o o o :=
    count_read_start am_refl am_refl am_refl
  have first := count_read_next ho start (zero e).1 (.inl ⟨yes,(zero e).1,(zero e).1⟩)
  have next₁ := count_read_next he first two
    (.inr ⟨fun h => am_one_live w (no₁ h),am_refl,am_refl⟩)
  have next₂ := count_read_next hn next₁ ne
    (.inr ⟨fun h => am_one_live w (am_rev (no₂ h)),am_refl,am_refl⟩)
  obtain ⟨s,ej⟩ := (an_group w).reversible.toProbeSum.total e j
  exact ⟨j,n,s,nn,count_read_next (rc_succ hn ne) next₂ qe (.inl ⟨last,two,ej⟩),ne⟩

#print axioms bq_diagonal
#print axioms bq_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
