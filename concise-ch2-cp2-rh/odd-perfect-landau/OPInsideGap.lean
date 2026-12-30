import OPCellBulk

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

/-- Two readings with a common offset cannot agree modulo
    the prime if both the sum and the positive gap are below it. -/
theorem op_inside_gap (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (less : Smaller Q e o x y) (xy : IntrinsicSum Q x y t) (tp : Smaller Q e o t p)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y c)
    (ae : IntrinsicSum Q a z b) (ce : IntrinsicSum Q c z s)
    (pb : CountDvd Q e o p b) (ps : CountDvd Q e o p s) : False := by
  obtain ⟨k,hk,nk,xk⟩ := less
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
  rcases count_euclid w hp ht hk tl pl with pt|pk
  · exact read_no_back w tp (divisor_within w hp.1 nt pt)
  have yt : Within Q e o y t := ⟨x,hx,an_swap w xy⟩
  exact read_no_back w tp (within_trans w (divisor_within w hp.1 nk pk) (within_trans w ky yt))

#print axioms op_inside_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
