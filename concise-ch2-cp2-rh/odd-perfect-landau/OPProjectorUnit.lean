import OPProjectorSplit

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

/-- The whole norm sees the unit exactly when its image is
    immediate and its generator lies above the band. -/
theorem op_projector_unit (w : rw_marked Q e o f M D P)
    (proj : OPBandProjector Q e o m v) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xm : Within Q e o x m) (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n) :
    CongruentCount Q e o n v e ↔ Smaller Q e o m n ∧ CountCover Q e o n := by
  constructor
  · intro hit
    obtain ⟨a,l,b,s,t,prod,aa,la,_,nt,_,pow⟩ := proj
    obtain ⟨hm,ha⟩ := op_row_counts w prod
    have hl := count_mul w ha ha aa
    have ab : CountDvd Q e o a b := ⟨l,hl,aq_comm w la (cd_axis w ha)⟩
    have all := (op_band_all w prod).2.1
    exact op_band_back w hx nx xx ce hm xm (count_mul w hl ha la)
      (fun d hd nd dm => cd_trans w (all d hd nd dm) ab) (rpow_count pow) nt pow hit
  rintro ⟨mn,cover⟩
  have hc := count_mul w hx hx xx
  have hn := (count_image_prime w (rc_succ hc ce) (roc_live w hc ce)).mpr cover
  exact op_projector_high w proj hx xm xx ce hn mn (cd_self w hn.1)

#print axioms op_projector_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
