import BRReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b l u x : X}

/-- A rational square root of a count would give a count root.
    Such a root cannot lie strictly between consecutive counts. -/
theorem bn_between (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hx : rc_count Q e o x) (step : IntrinsicSum Q a e b)
    (aa : am_mul Q e o a a l) (bb : am_mul Q e o b b u)
    (lo : Smaller Q e o l x) (hi : Smaller Q e o x u) : ¬ BPSquare Q e o x := by
  intro sq
  obtain ⟨r,hr,rr⟩ := bh_root w hx sq
  have ar := bh_square_lt w ha hr aa rr lo
  obtain ⟨d,hd,nd,rd⟩ := bh_square_lt w hr (rc_succ ha step) rr bb hi
  obtain ⟨c,hc,cd⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨t,rc⟩ := (an_group w).reversible.toProbeSum.total r c
  have ta := rc_injective w ((rc_add_step w cd rc).mp rd) step am_refl
  exact read_no_back w ar ⟨c,hc,(ag_rows w am_refl am_refl ta).mp rc⟩

#print axioms bn_between
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
