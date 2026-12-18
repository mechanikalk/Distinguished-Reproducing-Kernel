import RHCalibrationAlgebra

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- With a nonblank argument fixed, the other argument may move
    within its reading. A blank argument imposes no restriction. -/
def CalMove (E : X → X → X → Prop) (o k x y : X) :=
  ¬ CalRow E k o → E k x y

theorem calibration_move (w : rw_marked Q e o f M D P) :
    CalMove (Contact.Agree Q) o k x y ↔ (¬ Origin Q k → Same Q k x y) := by
  constructor
  · exact fun h nk => (frame_directional w.1).mp
      (h (fun r => nk ((am_is_zero w).mpr (calibration_row.mp r))))
  exact fun h nk => (frame_directional w.1).mpr
    (h (fun r => nk (calibration_row.mpr ((am_is_zero w).mp r))))

theorem calibration_left (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o x k a) :
    CalMove (Contact.Agree Q) o k x y ↔ ap_value Q e o y k a := by
  constructor
  · intro h
    rcases ag_classify w k with zero|⟨t,kt⟩
    · exact ap_compat w (ap_null w zero y) am_refl am_refl
        (ap_unique w (ap_null w zero x) p)
    have s := (calibration_move w).mp h (fun z => z t kt)
    exact ap_change w p (fun i ri => (s i ri).symm)
  exact fun r => (calibration_move w).mpr (fun nk => ap_equal w nk p r)

theorem calibration_right (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o k x a) :
    CalMove (Contact.Agree Q) o k x y ↔ ap_value Q e o k y a := by
  obtain ⟨b,_,ab,ba,_⟩ := am_star_total w p.1
  have step := calibration_left (y:=y) w (ap_swap w p ab)
  exact ⟨fun h => ap_swap w (step.mp h) ba,fun r => step.mpr (ap_swap w r ab)⟩

/-- Change the first argument by a multiple of a specified vector
    until the prescribed pairing value is reached. -/
theorem calibration_adjust (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (h : ap_value Q e o v y b) (nz : ¬ SameRow Q b o) (x : X) :
    ∃ t u z, am_mul Q e o t v u ∧ IntrinsicSum Q x u z ∧ ap_value Q e o z y a := by
  obtain ⟨c,xc,_⟩ := ap_total w x y
  obtain ⟨d,cd⟩ := (an_group w).reversible.onto c a
  obtain ⟨t,tb⟩ := ap_divide w h.1 (az_diff_axis w xc.1 ra cd) nz
  obtain ⟨u,tv,_⟩ := am_total w (ad_axis w tb) v
  obtain ⟨z,xu⟩ := (an_group w).reversible.toProbeSum.total x u
  exact ⟨t,u,z,tv,xu,ap_add w xc (ap_linear w h tv tb) xu cd⟩

/-- If both basis readings vanish, the second argument is blank. -/
theorem calibration_zero (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o e y a) (q : ap_value Q e o f y b)
    (za : Origin Q a) (zb : Origin Q b) : Origin Q y := by
  have silent (t : X) (p : ap_value Q e o t y o) (live : ¬ Origin Q t) : Same Q t y o := by
    have move := (calibration_right (y:=o) w p).mpr (ap_null w (ra_origin w) t)
    exact (calibration_move w).mp move live
  have ne : ¬ Origin Q e := fun z => am_one_live w ((am_is_zero w).mp z)
  exact (am_is_zero w).mpr (av_separate w
    (silent e (ap_compat w p am_refl am_refl ((am_is_zero w).mp za)) ne)
    (silent f (ap_compat w q am_refl am_refl ((am_is_zero w).mp zb)) (af_live w)))

#print axioms CalMove
#print axioms calibration_move
#print axioms calibration_left
#print axioms calibration_right
#print axioms calibration_adjust
#print axioms calibration_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
