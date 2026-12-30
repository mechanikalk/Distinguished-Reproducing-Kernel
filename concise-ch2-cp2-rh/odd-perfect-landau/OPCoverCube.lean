import OPCoverBlocks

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

/-- The cube of any common multiple through n absorbs every
    power through n squared whose base is positive and at most n. -/
theorem op_cover_cube (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n s)
    (hc : rc_count Q e o c) (ct : rpow_at Q e o c t y)
    (all : ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a n → CountDvd Q e o a c)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pn : Within Q e o p n)
    (pow : rpow_at Q e o p i h) (hs : Within Q e o h s) : CountDvd Q e o h y := by
  obtain ⟨a,b,ha,na,aa,part⟩ := op_cover_blocks w hp np pow
  have hb := count_mul w ha ha aa
  have bh : CountDvd Q e o b h := by
    rcases part with eq|pb
    · exact cd_move w (cd_self w hb) am_refl (am_rev eq)
    exact ⟨p,hp,aq_comm w pb (cd_axis w hb)⟩
  have an := op_cover_square w ha na hn aa nn
    (within_trans w (divisor_within w hb (op_pow_live w np pow) bh) hs)
  have ac := all a ha na an
  obtain ⟨g,hg,cc⟩ := cd_mul w hc hc
  have cg := (rpow_step w (rpow_succ (rpow_one w (cd_axis w hc)) two cc) three).mp ct
  have bg := op_pair_dvd w ha hc ac ac aa cc
  rcases part with eq|pb
  · exact cd_trans w (cd_move w bg (am_rev eq) am_refl) ⟨c,hc,aq_comm w cg (cd_axis w hg)⟩
  exact op_pair_dvd w hb hg (all p hp np pn) bg pb cg

#print axioms op_cover_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
