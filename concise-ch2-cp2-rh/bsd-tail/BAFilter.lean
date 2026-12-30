import BEReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h g t d x y : X}

/-- Every nonzero product for the enlarged mask can be read unchanged
    using the original mask. Each prime in it missed both masks. -/
theorem ba_filter (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (ht : rc_count Q e o t) (th : am_mul Q e o t h g)
    (orig : BUCoeff Q e o A B h d x) (cut : BUCoeff Q e o A B g d y) :
    SameRow Q y o ∨ SameRow Q y x := by
  have hg : CountDvd Q e o h g := ⟨t,ht,aq_comm w th (cd_axis w hh)⟩
  have keep : SameRow Q y o ∨ BUCoeff Q e o A B h d y := by
    refine cut (fun i v => SameRow Q v o ∨ BUCoeff Q e o A B h i v)
      (fun _ _ ie ve => .inr (bu_start ie ve)) ?_
    intro p k b a i u v z block loc ih uv
    rcases ih with vo|prev
    · exact .inl ((am_zero w uv).mpr (.inr vo))
    rcases loc with ⟨_,uo⟩|⟨miss,read⟩
    · exact .inl ((am_zero w uv).mpr (.inl uo))
    refine .inr (bu_push block ?_ prev uv)
    exact .inr ⟨fun ph => miss (cd_trans w ph hg),read⟩
  exact keep.elim (fun yo => .inl yo) (fun got => .inr (bu_unique w (bu_law w hA hB hh) got orig))

/-- Each nonunit positive divisor of the new multiplier supplies an
    omitted prime in its own product. -/
theorem ba_blank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (ht : rc_count Q e o t) (th : am_mul Q e o t h g)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (de : ¬ SameRow Q d e)
    (dt : CountDvd Q e o d t) (cut : BUCoeff Q e o A B g d y) : SameRow Q y o := by
  obtain ⟨p,hp,pd⟩ := count_prime_factor w hd nd de
  have pg : CountDvd Q e o p g := cd_trans w (cd_trans w pd dt) ⟨h,hh,th⟩
  obtain ⟨_,_,_,_,_,_,loc,_,uv⟩ :=
    bu_strip w (bu_law w hA hB (count_mul w ht hh th)) cut hp pd
  exact (am_zero w uv).mpr (.inl (loc.resolve_right (fun read => read.1 pg)).2)

#print axioms ba_filter
#print axioms ba_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
