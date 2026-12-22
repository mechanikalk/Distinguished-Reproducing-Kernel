import OPForkEvenRows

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

/-- For an odd nonunit modulus every root is either an even root
    or the complement of one. The two rows of each pair differ. -/
theorem op_fork_even_double (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m)
    (ne : ¬ SameRow Q m e) (odd : ¬ CountDvd Q e o d m) :
    OPForkDouble Q (fun x => OPForkRoot Q e o m x ∧ CountDvd Q e o d x)
      (OPForkRoot Q e o m) (fun x a => SameRow Q x a ∨ IntrinsicSum Q x a m) := by
  have hd := rc_succ (count_one w) two
  refine ⟨?_,?_,?_,?_⟩
  · rintro x y a _ _ xy (xa|xa)
    · exact .inl (am_trans (am_rev xy) xa)
    exact .inr ((ag_rows w xy am_refl am_refl).mp xa)
  · intro y ry
    rcases cd_decide w hd ry.1 with dy|oy
    · exact ⟨y,⟨ry,dy⟩,.inl am_refl⟩
    obtain ⟨x,rx,yx⟩ := op_fork_prime_reflect w hm ne ry
    have dx := residue_gap_dvd w hd rx.1 yx
      (residue_trans w hd (op_odd w two ry.1 oy) (residue_symm (op_odd w two hm odd)))
    exact ⟨x,⟨rx,dx⟩,.inr (an_swap w yx)⟩
  · rintro x y a b ex ey _ _ (xa|xa) (yb|yb) ab
    · exact am_trans (am_trans xa ab) (am_rev yb)
    · exact (odd (cd_add w ey.2 (cd_move w ex.2 am_refl (am_trans xa ab)) yb)).elim
    · exact (odd (cd_add w ex.2 (cd_move w ey.2 am_refl (am_trans yb (am_rev ab))) xa)).elim
    exact (an_group w).cancel ((ag_rows w ab am_refl am_refl).mp (an_swap w xa)) (an_swap w yb) am_refl
  intro x ex
  obtain ⟨y,ry,xy⟩ := op_fork_prime_reflect w hm ne ex.1
  have diff : ¬ SameRow Q x y := fun eq => odd (cd_add w ex.2 (cd_move w ex.2 am_refl eq) xy)
  refine ⟨x,y,ex.1,ry,.inl am_refl,.inr xy,diff,?_⟩
  rintro c _ (xc|xc)
  · exact .inl (am_rev xc)
  exact .inr ((an_group w).cancel xc xy am_refl)

/-- The even roots give exactly half the root rows. -/
theorem op_fork_even_half (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m)
    (ne : ¬ SameRow Q m e) (odd : ¬ CountDvd Q e o d m)
    (prod : OPRowProduct Q e o (OPForkRoot Q e o m) k v) (ii : IntrinsicSum Q i i k) :
    ∃ u, OPRowProduct Q e o (fun x => OPForkRoot Q e o m x ∧ CountDvd Q e o d x) i u := by
  obtain ⟨n,u,rows⟩ := op_fork_even_rows w (rc_succ (count_one w) two) prod
  obtain ⟨l,nn⟩ := (an_group w).reversible.toProbeSum.total n n
  have pair := op_fork_even_double w two hm ne odd
  obtain ⟨_,all⟩ := op_fork_double w rows (fun _ hit => hit.1) pair nn
  have lk := op_fork_row_unique w all prod (fun _ => Iff.rfl)
  exact ⟨u,op_fork_row_move w rows (ri_half_unique w nn ii lk)⟩

theorem op_fork_even (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m)
    (ne : ¬ SameRow Q m e) (odd : ¬ CountDvd Q e o d m)
    (prod : OPRowProduct Q e o (OPForkRoot Q e o m) k v) (je : IntrinsicSum Q j e h)
    (pow : rpow_at Q e o d h k) (prev : rpow_at Q e o d j i) :
    ∃ u, OPRowProduct Q e o (fun x => OPForkRoot Q e o m x ∧ CountDvd Q e o d x) i u :=
  op_fork_even_half w two hm ne odd prod ((ri_double w two).mp ((rpow_step w prev je).mp pow))

#print axioms op_fork_even_double
#print axioms op_fork_even_half
#print axioms op_fork_even
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
