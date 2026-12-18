import RHRepeatForce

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
variable {H G A B U V R S N T : X → X → Prop}


/-- A change fixing e fixes every point obtained from e by a line
    motion. If it moved such a point, every direction would contain e. -/
theorem repeat_fixed (sym : ∀ x y, Q x y → Q y x)
    (off : ¬ ∀ y, Contact.A Q e y) (move : pmv_pair Q H G)
    (ee : H e e) (xz : H x z) (leg : LineMotion Q A) (ex : A e x) :
    SameRow Q x z := by
  rcases pmv_spread sym move xz with same|sep
  · exact same
  apply False.elim
  apply off
  intro y
  obtain ⟨v,yv⟩ := move.1.1 y
  apply frame_direction.mpr
  rcases pmv_spread sym move yv with fixed|other
  · exact total_aligned_flip ((leg.2.2 ex y).mpr (rw_align (sep y v yv fixed)))
  exact rw_align (other e e ee am_refl)

/-- The second image has a unique row once the first row is known.
    This is prior to the field and the comparison frame. -/
theorem repeat_unique (sym : ∀ x y, Q x y → Q y x)
    (off : ¬ ∀ y, Contact.A Q e y) (p : sc_pair Q H G) (q : sc_pair Q A B)
    (ex : H e x) (xa : H x a) (ey : A e y) (yb : A y b) (xy : SameRow Q x y) :
    SameRow Q a b := by
  obtain ⟨U,h,sat⟩ := ge_saturate p
  obtain ⟨u,ua⟩ := q.1.2.1 a
  have both := pmv_of (sc_join h (rb_shift_back q))
  have fixed := repeat_fixed sym off both ⟨y,sat _ _ _ ex xy,ey⟩
    ⟨a,sat _ _ _ xa am_refl,ua⟩ p.1 ex
  exact rw_pair_congr q ua yb (am_trans (am_rev fixed) xy)

#print axioms repeat_fixed
#print axioms repeat_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
