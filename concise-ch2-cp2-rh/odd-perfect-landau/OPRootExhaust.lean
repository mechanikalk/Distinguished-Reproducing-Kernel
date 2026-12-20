import OPRootRemainder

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

/-- At the final return both offsets are one. If z misses
    every row, every weight vanishes, hence so does the total. -/
theorem op_root_finish (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hq : rc_count Q e o q) (hz : rc_count Q e o z)
    (pe : CongruentCount Q e o r p e) (be : CongruentCount Q e o r b e)
    (miss : ∀ i a, rc_count Q e o i → Smaller Q e o i s →
      rpow_at Q e o q i a → ¬ CongruentCount Q e o r a z)
    (trace : OPRootTrace Q e o q z p b m x y) (ms : Within Q e o m s) :
    CountDvd Q e o r x := by
  refine trace (fun i t _ => Within Q e o i s → CountDvd Q e o r t) ?_ ?_ ms
  · exact fun _ _ _ _ to' _ _ => cd_zero w hr.1 to'
  intro i j a v u t x _ _ prev ie qi pv line tu _ js
  have short := op_grid_pred w ie js
  obtain ⟨k,hk,_,ik⟩ := id short
  have bv := residue_trans w hr.1 be (residue_symm (op_unit_power w hr pe pv))
  have ru := op_root_line w hr (op_period_power_count w hq qi) hz line bv
    (miss i a (rpow_count qi) short qi)
  exact cd_add w (prev ⟨k,hk,ik⟩) ru tu

/-- All the roots with this length are exhausted by the orbit.
    The negative conclusion is sufficient here and uses no
    conversion of a negation to a choice of index. -/
theorem op_root_exhaust (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hq : rc_count Q e o q) (hz : rc_count Q e o z)
    (rs : ¬ CountDvd Q e o r s) (rz : ¬ CountDvd Q e o r z)
    (qs : rpow_at Q e o q s g) (ge : CongruentCount Q e o r g e)
    (early : ∀ i a, rc_count Q e o i → (¬ SameRow Q i o) → Smaller Q e o i s →
      rpow_at Q e o q i a → ¬ CongruentCount Q e o r a e)
    (miss : ∀ i a, rc_count Q e o i → Smaller Q e o i s →
      rpow_at Q e o q i a → ¬ CongruentCount Q e o r a z)
    (zs : rpow_at Q e o z s b) (be : CongruentCount Q e o r b e) : False := by
  have ss : Within Q e o s s := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨x,y,scan,_,live⟩ := op_root_remainder w hr hq hz rs rz qs ge early qs zs ss
  exact live (fun so => rs (cd_zero w hr.1 so)) (op_root_finish w hr hq hz ge be miss scan ss)

#print axioms op_root_finish
#print axioms op_root_exhaust
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
