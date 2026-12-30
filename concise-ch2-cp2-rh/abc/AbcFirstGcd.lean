import AbcColumnContrast

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x y g a b t : X}

/-- Removing the common factor leaves coprime cofactors whose squares
    still have unit gcd. Scale their gcd test by the common square. -/
theorem abc_first_gcd (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (gcd : CountGCD Q e o x y g)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b) (gg : am_mul Q e o g g t) :
    CountGCD Q e o a b t := by
  obtain ⟨h,i,j,common,_,hi,_,hj,hi',hj',cop,_,_⟩ := abc_residual_data w hx nx hy
  have gh := count_gcd_unique w gcd common
  have hh := am_move w gg gh gh am_refl
  obtain ⟨u,hu,ii⟩ := cd_mul w hi hi
  obtain ⟨v,hv,jj⟩ := cd_mul w hj hj
  have tu := aq_quad w hi' hi' hh ii xx
  have tv := aq_quad w hj' hj' hh jj yy
  have nj : ¬ SameRow Q j o := fun jo => ny ((am_zero w hj').mpr (.inr jo))
  have squares := abc_coprime_square w hj nj hi (fun c hc cj ci => cop c hc ci cj) jj ii
  obtain ⟨d,small⟩ := count_gcd w hu hv
  have de := squares d small.1 small.2.2.1 small.2.1
  have ht := count_mul w gcd.1 gcd.1 gg
  refine ⟨ht,⟨u,hu,tu⟩,⟨v,hv,tv⟩,?_⟩
  intro c k l m n hc hk ka kb kt cl cm
  have hn := count_mul w hk ht kt
  have nd := am_move w (am_one_right w (cd_axis w hn)) am_refl (am_rev de) am_refl
  exact small.2.2.2 c n l m n hc hn
    (am_compose w kt tu ka) (am_compose w kt tv kb) nd cl cm

#print axioms abc_first_gcd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
