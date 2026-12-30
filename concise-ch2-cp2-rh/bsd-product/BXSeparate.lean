import BXStrip

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c j k p r s t u v x y z N T : X}

/-- Separate the repetition at a good prime using its measured
    displacement. When p does not divide the index, the repetition
    starts and ends at the unit pair. -/
theorem bx_separate (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (good : ¬ BQCritical Q e o p c)
    (single : ∀ b, BQCount Q e o p c b → SameRow Q N b)
    (Nz : IntrinsicSum Q N z o) (prod : BXProduct Q e o c x y) :
    ∃ k d a u h v, rpow_at Q e o p k d ∧ BQRepeat Q e o p z k u h ∧
      BXProduct Q e o c a v ∧ ¬ CountDvd Q e o p a ∧
      am_mul Q e o d a x ∧ am_mul Q e o u v y := by
  rcases cd_decide w hp.1 (bx_input w prod).1 with px|miss
  · obtain ⟨k,d,a,u,v,⟨_,_,pk,_,pa,da⟩,loc,tail,uv⟩ := bx_strip w prod hp px
    obtain ⟨_,b,t,h,read,bt,walk⟩ := loc.resolve_left (fun hit => good hit.1)
    have tz := an_unique w bt ((ag_rows w (single b read) am_refl am_refl).mp Nz)
    exact ⟨k,d,a,u,h,v,pk,bx_repeat_move w walk am_refl tz am_refl,tail,pa,da,uv⟩
  exact ⟨o,e,x,e,e,y,rpow_zero (cd_axis w hp.1),fun _ start _ => start o am_refl,
    prod,miss,am_one_left,am_one_left⟩

/-- Multiplying three consecutive readings by a common cofactor
    preserves the recurrence even for a blank cofactor. -/
theorem bx_scale (w : rw_marked Q e o f M D P)
    (ax : am_mul Q e o a x u) (by' : am_mul Q e o b x v) (cx : am_mul Q e o c x t)
    (pa : am_mul Q e o p a r) (Tb : am_mul Q e o T b s)
    (cr : IntrinsicSum Q c r s) (pu : am_mul Q e o p u j) (Tv : am_mul Q e o T v k) :
    IntrinsicSum Q t j k :=
  ad_right w (an_group w) cr cx (am_compose w pa ax pu) (am_compose w Tb by' Tv)

#print axioms bx_separate
#print axioms bx_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
