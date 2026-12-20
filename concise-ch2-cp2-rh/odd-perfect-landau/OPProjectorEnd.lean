import OPProjectorWindow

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

/-- At the last endpoint below the norm, any surviving prime must be
    the entire norm. Conversely an immediate image survives that far. -/
theorem op_projector_end (w : rw_marked Q e o f M D P)
    (proj : OPBandProjector Q e o c v)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n) :
    (¬ CountDvd Q e o n v) ↔ CountCover Q e o n := by
  have hc := count_mul w hx hx xx
  have hn := rc_succ hc ce
  have nn := roc_live w hc ce
  have test := op_projector_nonzero w proj hx nx (count_square_bound w hx xx) xx ce
  constructor
  · intro miss
    obtain ⟨p,hp,⟨y,hy,ny,cy⟩,pn⟩ := test.mp miss
    obtain ⟨k,hk,ke⟩ := (rc_cases hy).resolve_left ny
    have np := count_bound_antisymm w
      ⟨k,hk,an_swap w (az_rotate w ke (an_swap w ce) (an_swap w cy))⟩
      (divisor_within w hp.1 nn pn)
    exact (count_image_prime w hn nn).mp ⟨hn,nn,
      fun ne => hp.2.2.1 (am_trans (am_rev np) ne),
      fun r s hr hs rs => hp.2.2.2 r s hr hs (am_move w rs am_refl am_refl np)⟩
  intro cover
  exact test.mpr ⟨n,(count_image_prime w hn nn).mpr cover,
    ⟨e,count_one w,am_one_live w,ce⟩,cd_self w hn⟩

#print axioms op_projector_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
