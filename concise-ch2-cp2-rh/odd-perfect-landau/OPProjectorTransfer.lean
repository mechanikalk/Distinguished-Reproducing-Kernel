import OPProjectorUnit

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

/-- A prime of the norm above the input is unique up to its row.
    Thus a surviving prime above the endpoint must be this one. -/
theorem op_projector_transfer (w : rw_marked Q e o f M D P)
    (proj : OPBandProjector Q e o m v)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xm : Within Q e o x m)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n)
    (hp : CountPrime Q e o p) (xp : Smaller Q e o x p) (pn : CountDvd Q e o p n) :
    (¬ CountDvd Q e o n v) ↔ Smaller Q e o m p := by
  have test := op_projector_nonzero w proj hx nx xm xx ce
  constructor
  · intro miss
    obtain ⟨r,hr,mr,rn⟩ := test.mp miss
    have xr := (op_bound w hr.1 hx).resolve_left
      (fun rx => read_no_back w mr (within_trans w rx xm))
    obtain ⟨q,hq,pq⟩ := pn
    have rp := (op_large w hx nx xx ce hp xp hq pq).2.2.1 r hr xr rn
    obtain ⟨t,ht,nt,mt⟩ := mr
    exact ⟨t,ht,nt,(ag_rows w am_refl am_refl rp).mp mt⟩
  exact fun mp => test.mpr ⟨p,hp,mp,pn⟩

#print axioms op_projector_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
