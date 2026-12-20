import OPDonorLength

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If x returns to the unit modulo r but misses modulo r², a return
    of x^k modulo r² forces r to divide k. Only the first correction
    in the power expansion is needed, so this includes two. -/
theorem op_return_once (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r p)
    (hx : rc_count Q e o x) (he : CongruentCount Q e o r x e)
    (miss : ¬ CongruentCount Q e o p x e)
    (pow : rpow_at Q e o x k a) (back : CongruentCount Q e o p a e) :
    CountDvd Q e o r k := by
  have hp := count_mul w hr.1 hr.1 rr
  have np := aq_live w rr hr.2.1 hr.2.1
  have nx : ¬ SameRow Q x o := by
    intro xo
    obtain ⟨b,hb,rb⟩ := residue_dvd_transport w hr.1 he (cd_zero w hr.1 xo)
    exact hr.2.2.1 (factor_one w hr.1 hb rb).1
  obtain ⟨y,hy,ye⟩ := (rc_cases hx).resolve_left nx
  have ey := an_swap w ye
  have ry := residue_gap_dvd w hr.1 hy ey (residue_symm he)
  obtain ⟨u,hu,ru⟩ := id ry
  have free : ¬ CountDvd Q e o r u := by
    rintro ⟨c,hc,rc⟩
    exact miss (residue_symm (residue_add_multiple w (count_one w) hp np hc
      (am_compose w rr rc ru) ey))
  obtain ⟨g,h,s,l,_,_,_,hg,yg,kh,ys,el,_⟩ := op_return_triangle w hr hy ry ey pow
  have hs := count_add w (rpow_count pow) (count_mul w hy hg yg) kh
  have pl := residue_gap_dvd w hp (count_mul w hy hs ys) el (residue_symm back)
  obtain ⟨b,_,us⟩ := cd_mul w hu hs
  have rb := op_unscale w hr.2.1 hr.1 rr (op_reassociate w ru us ys) pl
  have rs := (count_euclid w hr hu hs us rb).resolve_left free
  have rh := cd_trans w ry (show CountDvd Q e o y h from ⟨g,hg,yg⟩)
  exact cd_diff w hr.1 (rpow_count pow) rh rs (an_swap w kh)

#print axioms op_return_once
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
