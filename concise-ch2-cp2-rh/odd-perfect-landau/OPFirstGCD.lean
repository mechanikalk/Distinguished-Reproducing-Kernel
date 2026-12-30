import OPFirst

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

/-- If p divides b and the cofactor in r is coprime to b, removing p
    from the greatest common divisor leaves just the unit. -/
theorem op_cofactor_gcd (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (pb : CountDvd Q e o p b) (hq : rc_count Q e o q) (pq : am_mul Q e o p q r)
    (cop : CountCoprime Q e o b q) : CountGCD Q e o b r p := by
  have pr : CountDvd Q e o p r := ⟨q,hq,pq⟩
  obtain ⟨g,gcd⟩ := count_gcd w hb (count_mul w hp hq pq)
  obtain ⟨k,hk,pk⟩ := count_greatest w gcd hp pb pr
  have kg : CountDvd Q e o k g := ⟨p,hp,aq_comm w pk (cd_axis w hk)⟩
  have ke := cop k hk (cd_trans w kg gcd.2.1) (op_unscale w np hk pk pq gcd.2.2.1)
  have gp := am_congr w pk (am_one_right w (cd_axis w hp)) am_refl ke
  refine ⟨hp,pb,pr,?_⟩
  intro c l x y z hc hl lb lr lp cx cy
  exact gcd.2.2.2 c l x y z hc hl lb lr (am_move w lp am_refl (am_rev gp) am_refl) cx cy

/-- At the first even input sharing a prime with b, that prime exceeds
    the input. Every prime of the cofactor occurred earlier, so none
    can divide b. The shared prime is the entire greatest common divisor. -/
theorem op_first_gcd (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hb : rc_count Q e o b) (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r)
    (hp : CountPrime Q e o p) (pb : CountDvd Q e o p b) (pr : CountDvd Q e o p r)
    (first : ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o t y →
      am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v) :
    (¬ SameRow Q y o) ∧ Smaller Q e o y p ∧ CountGCD Q e o b r p ∧
      ∀ q, rc_count Q e o q → am_mul Q e o p q r → CountCoprime Q e o b q := by
  have ny : ¬ SameRow Q y o := by
    intro yo
    have co := (am_zero w yy).mpr (.inl yo)
    have re := am_rev ((rc_add_zero w co).mp (an_swap w ce))
    obtain ⟨k,hk,pk⟩ := cd_move w pr am_refl re
    exact hp.2.2.1 (factor_one w hp.1 hk pk).1
  have yp : Smaller Q e o y p := by
    apply (op_bound w hp.1 hy).resolve_left
    intro py
    obtain ⟨t,u,v,ht,dt,ty,tt,ue,pv⟩ := (op_earlier w two hy dy yy ce hp pr).mp py
    exact hp.2.2.1 (first t u v ht dt ty tt ue p hp.1 pb pv)
  have cop : ∀ q, rc_count Q e o q → am_mul Q e o p q r → CountCoprime Q e o b q := by
    intro q hq pq k hk kb kq
    apply (hs_row_cases w k e).resolve_right
    intro ke
    have nk : ¬ SameRow Q k o := by
      obtain ⟨a,_,ka⟩ := kq
      exact fun ko => roc_live w (count_mul w hy hy yy) ce
        ((am_zero w pq).mpr (.inr ((am_zero w ka).mpr (.inl ko))))
    obtain ⟨l,hl,lk⟩ := count_prime_factor w hk nk ke
    obtain ⟨_,t,u,v,ht,dt,ty,tt,ue,lv⟩ :=
      (op_previous_factors w two hy ny dy yy ce hp yp hq pq hl).mp (cd_trans w lk kq)
    exact hl.2.2.1 (first t u v ht dt ty tt ue l hl.1 (cd_trans w lk kb) lv)
  obtain ⟨q,hq,pq⟩ := pr
  exact ⟨ny,yp,op_cofactor_gcd w hb hp.1 hp.2.1 pb hq pq (cop q hq pq),cop⟩

#print axioms op_cofactor_gcd
#print axioms op_first_gcd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
