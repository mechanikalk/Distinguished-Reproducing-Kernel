import BEColumnPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h g a b c d i j k l m n p q r s t u v x y z N Z : X}

/-- The local trace fits the side-length box. Adding the prime to
    the omission mask acts by the three-term identity on every positive
    input, with blanks at spacings that miss the input. -/
theorem be_column (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (ph : am_mul Q e o p h g) (fp : BUCoeff Q e o A B h p a) :
    Box Q e o a p ∧ BEFilter Q e o p a (BUCoeff Q e o A B h) (BUCoeff Q e o A B g) := by
  have law := bu_law w hA hB hh
  have out := bu_law w hA hB (count_mul w hp.1 hh ph)
  have bound := be_column_box w hA hB hh hp keep fp
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine ⟨bound,?_⟩
  intro n x y z t _ _ fx first second gt
  rcases first with ⟨b,hb,pb,fy⟩|⟨miss,yo⟩
  · have pn : CountDvd Q e o p n := ⟨b,hb,pb⟩
    have to' := bu_omit w out hp ⟨h,hh,ph⟩ pn gt
    obtain ⟨m,hm,pm,stride⟩ := second.resolve_right (fun no => no.1 pn)
    have bm := (am_cancel w hp.2.1 pb pm).mpr am_refl
    obtain ⟨l,r,pz,ay,xl⟩ := be_column_multiple w law hp keep fp hm pm fx
      (bu_move w fy bm am_refl) stride
    exact ⟨l,r,r,pz,ay,xl,(ag_rows w to' am_refl am_refl).mpr (zero r).1⟩
  have zo := (second.resolve_left (fun yes => by
    obtain ⟨b,hb,pb,_⟩ := yes
    exact miss ⟨b,hb,pb⟩)).2
  have xt := bu_unique w out (be_keep w hA hB hh hp ph miss fx) gt
  exact ⟨o,o,x,am_move w (am_zero_right w (cd_axis w hp.1)) am_refl (am_rev zo) am_refl,
    am_move w (am_zero_right w (bx_box_axis w bound)) am_refl (am_rev yo) am_refl,
    (zero x).2,(rc_add_zero w am_refl).mpr (am_rev xt)⟩

#print axioms be_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
