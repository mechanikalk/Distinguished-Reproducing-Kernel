import BSDReturn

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
variable {K L : X → X → X → Prop}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- At a blank base trace the mixed coefficient gives the entire
    change. Squaring and retaining the same multiplier gives
    b² n = d² (t² n), including the case of coincident shifts. -/
theorem bi_gap (w : rw_marked Q e o f M D P)
    (seq : HVSequence Q e o i q C) (rd : Aligned Q e d) (zd : IntrinsicSum Q z d s)
    (base : HVAt Q C z z o l) (mix : HVAt Q C z s c t) (atS : HVAt Q C s s b k)
    (tt : am_mul Q e o t t a) (an' : am_mul Q e o a n r)
    (bb : am_mul Q e o b b y) (yn : am_mul Q e o y n m)
    (dd : am_mul Q e o d d x) : am_mul Q e o x r m := by
  obtain ⟨co,⟨u,dt,cu⟩,_⟩ := (hv_arithmetic w seq).2 z s d c t b k o l rd zd mix atS base
  have ub := (rc_add_zero w co).mp (an_swap w cu)
  have db := am_move w dt am_refl am_refl ub
  have xa := aq_quad w db db dd tt bb
  obtain ⟨_,xr,_⟩ := am_total w (am_closed w dd rd) r
  exact am_move w xr am_refl am_refl (am_rev (am_assoc w xa an' yn xr))

#print axioms bi_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
