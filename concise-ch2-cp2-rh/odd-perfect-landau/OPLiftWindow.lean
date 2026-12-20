import OPLiftLarge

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

/-- Keep the quotient h of the supplied z. Its double is a positive
    input with norm p, even when p is only known to be odd and above one. -/
theorem op_lift_window_back (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : rc_count Q e o p) (ne : ¬ SameRow Q p e) (odd : ¬ CountDvd Q e o d p)
    (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q)
    (hh : rc_count Q e o h) (gh : am_mul Q e o g h z)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s)
    (zq : Smaller Q e o z q) (qs : CountDvd Q e o q s) :
    ∃ x a, IntrinsicSum Q h h x ∧ rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e p := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  obtain ⟨x,dbl⟩ := plus h h
  have hx := count_add w hh hh dbl
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := plus a e
  have bp := (op_lift_range_below w two three four hp ne odd pd pp hh dbl gh xx ae zz ce zq).mp qs
  have ap := (ag_rows w am_refl am_refl bp).mp ae
  refine ⟨x,a,dbl,hx,?_,xx,ap⟩
  intro xo
  exact ne (am_rev ((rc_add_zero w ((am_zero w xx).mpr (.inl xo))).mp (an_swap w ap)))

/-- For an odd prime p, a multiple of p+2 below p² whose norm is
    divisible by p² exists exactly when p is a positive even input's norm. -/
theorem op_lift_window (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q) :
    (∃ z c s, rc_count Q e o z ∧ Smaller Q e o z q ∧ CountDvd Q e o g z ∧
      am_mul Q e o z z c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s) ↔
    (∃ x a, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ CountDvd Q e o d x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e p) := by
  constructor
  · rintro ⟨z,c,s,_,zq,⟨h,hh,gh⟩,zz,ce,qs⟩
    obtain ⟨x,a,dbl,hx,nx,xx,ae⟩ :=
      op_lift_window_back w two hp.1 hp.2.2.1 odd pd pp hh gh zz ce zq qs
    exact ⟨x,a,hx,nx,⟨h,hh,(ri_double w two).mpr dbl⟩,xx,ae⟩
  rintro ⟨x,a,_,nx,⟨h,hh,dh⟩,xx,ae⟩
  have plus := (an_group w).reversible.toProbeSum.total
  have dbl := (ri_double w two).mp dh
  obtain ⟨z,hz,gh⟩ := cd_mul w (count_add w hp.1 (rc_succ (count_one w) two) pd) hh
  obtain ⟨j,dz⟩ := plus z z
  have jq := op_lower_forward w two hp.1 hp.2.1 pd pp dbl gh dz hh nx xx ae
  have zq := (op_bound w (count_mul w hp.1 hp.1 pp) hz).resolve_left
    (fun qz => read_no_back w jq (within_trans w qz ⟨z,hz,dz⟩))
  obtain ⟨c,_,zz⟩ := cd_mul w hz hz
  obtain ⟨s,ce⟩ := plus c e
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  have qs := (op_lift_range_below w two three four hp.1 hp.2.2.1 odd pd pp hh dbl gh
    xx ae zz ce zq).mpr am_refl
  exact ⟨z,c,s,hz,zq,⟨h,hh,gh⟩,zz,ce,qs⟩

#print axioms op_lift_window_back
#print axioms op_lift_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
