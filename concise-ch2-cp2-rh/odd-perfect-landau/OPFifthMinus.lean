import OPFifthMinusBounds

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If C+x+x³ = x²+x⁴+1 with x at least five, then four
    copies of C lie strictly between the consecutive squares
    starting at (2x²−x)². A square C would double its root
    to give a square in this gap. -/
theorem op_fifth_minus_gap {F C : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hx : rc_count Q e o x) (fx : Within Q e o F x)
    (xx : am_mul Q e o x x a) (xa : am_mul Q e o x a b) (xb : am_mul Q e o x b c)
    (ac : IntrinsicSum Q a c i) (bc : IntrinsicSum Q x b j)
    (ie : IntrinsicSum Q i e g) (gap : IntrinsicSum Q C j g) :
    ¬ ∃ y, rc_count Q e o y ∧ am_mul Q e o y y C := by
  rintro ⟨y,hy,yy⟩
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have ha := count_mul w hx hx xx
  obtain ⟨A,_,da⟩ := cd_mul w hd ha
  have ex := within_trans w (show Within Q e o e F from ⟨l,hl,an_swap w five⟩) fx
  have low := op_within_mul w hx ex (am_one_right w (cd_axis w hx)) xx
  obtain ⟨r,hr,xr⟩ := within_trans w low (show Within Q e o a A from ⟨a,ha,(ri_double w two).mp da⟩)
  obtain ⟨R,_,rr⟩ := cd_mul w hr hr
  obtain ⟨h,_,ta⟩ := cd_mul w ht ha
  obtain ⟨K,hk⟩ := (an_group w).reversible.toProbeSum.total h l
  obtain ⟨W,_,lx⟩ := cd_mul w hl hx
  obtain ⟨H,_,lc⟩ := cd_mul w hl (count_mul w hy hy yy)
  obtain ⟨z,hz,dy⟩ := cd_mul w hd hy
  have zz := aq_quad w (op_four w two three four) yy dy dy lc
  obtain ⟨u,rk,wh⟩ := op_fifth_minus_identity w two three four hx xx xa xb ac bc ie gap
    da hr xr rr ta hk lx lc
  obtain ⟨wk,q,v,rq,wq,kv⟩ := op_fifth_minus_bounds w two three four five hx fx xx da hr xr ta hk lx
  exact op_fifth_minus_between w hr rr hz zz rk wh wk rq wq kv

#print axioms op_fifth_minus_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
