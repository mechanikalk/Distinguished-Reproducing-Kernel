import OPLarge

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

/-- Two even roots below the same odd prime agree. For an ordered pair,
    the prime must divide the difference or the sum. The difference is
    too small and the even sum cannot reach twice the prime. -/
theorem op_ordered_roots (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x) (xp : Smaller Q e o x p)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (pb : CountDvd Q e o p b)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y) (yp : Smaller Q e o y p)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s) (ps : CountDvd Q e o p s)
    (hk : rc_count Q e o k) (xk : IntrinsicSum Q x k y) : SameRow Q x y := by
  rcases hs_row_cases w k o with ko|nk
  · exact (rc_add_zero w ko).mp xk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,xy⟩ := plus x y
  have ht := count_add w hx hy xy
  obtain ⟨u,_,xu⟩ := cd_mul w hx hy
  obtain ⟨v,_,xv⟩ := cd_mul w hx hk
  obtain ⟨j,_,yj⟩ := cd_mul w hy hk
  obtain ⟨l,hl,tl⟩ := cd_mul w ht hk
  have av := ag_distrib w xk xx xv xu
  have uj := ag_distrib w xk (aq_comm w xu (cd_axis w hy)) yj yy
  have vj := ad_right w (an_group w) xy xv yj tl
  have al := az_rotate w av vj uj
  have bl := bezout_translate w al (an_swap w ae) (an_swap w ce)
  have pl := cd_diff w hp.1 hl pb ps bl
  have ky : Within Q e o k y := ⟨x,hx,an_swap w xk⟩
  have ny : ¬ SameRow Q y o := fun yo => nk (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hk) ((ag_rows w am_refl am_refl yo).mp xk)).2
  have nt : ¬ SameRow Q t o := fun to' => ny (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hy) ((ag_rows w am_refl am_refl to').mp xy)).2
  have pt := (count_euclid w hp ht hk tl pl).resolve_right
    (fun pk => read_no_back w yp (within_trans w (divisor_within w hp.1 nk pk) ky))
  have tp : ¬ SameRow Q t p := fun eq => odd (cd_move w (cd_add w dx dy xy) am_refl eq)
  obtain ⟨g,pp⟩ := plus p p
  have gt := op_twice w hp.1 nt pt tp pp
  obtain ⟨r,xr⟩ := plus x p
  obtain ⟨h,hh,_,yh⟩ := id yp
  have tr := (op_shift w xy xr).mpr ⟨h,hh,yh⟩
  exact (read_no_back w xp ((op_shift w pp (an_swap w xr)).mp (within_trans w gt tr))).elim

/-- The even representative below an odd prime with a root exists and
    is forced independently of the initial root or the chosen quotient. -/
theorem op_single_root (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (root : TurnRoot Q e o p) :
    ∃ x a b, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ CountDvd Q e o d x ∧
      Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountDvd Q e o p b ∧
      ∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Smaller Q e o y p →
        am_mul Q e o y y c → IntrinsicSum Q c e s → CountDvd Q e o p s → SameRow Q y x := by
  obtain ⟨x,a,b,hx,nx,dx,xp,xx,ae,pb⟩ := op_even_root w two hp odd root
  refine ⟨x,a,b,hx,nx,dx,xp,xx,ae,pb,?_⟩
  intro y c s hy dy yp yy ce ps
  rcases rc_distance w hy hx with ⟨k,hk,yk|xk⟩
  · exact op_ordered_roots w hp odd hy dy yp yy ce ps hx dx xp xx ae pb hk yk
  exact am_rev (op_ordered_roots w hp odd hx dx xp xx ae pb hy dy yp yy ce ps hk xk)

#print axioms op_ordered_roots
#print axioms op_single_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
