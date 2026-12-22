import OPGridCommon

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

/-- The exponents on the product share a positive factor 8L.
    Here L = 16k and the distance product is over L² possible slots. -/
theorem op_grid_exponent {L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (twelve : am_mul Q e o t l s)
    (sixteen : am_mul Q e o l l b) (hk : rc_count Q e o k)
    (scale : am_mul Q e o b k L) (nL : ¬ SameRow Q L o)
    (ds : am_mul Q e o d s j) (ji : am_mul Q e o j L i)
    (dk : am_mul Q e o d k z) (LL : am_mul Q e o L L a) :
    ∃ r, rc_count Q e o r ∧ (¬ SameRow Q r o) ∧
      am_mul Q e o t r i ∧ am_mul Q e o z r a := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hL := count_mul w (count_mul w hl hl sixteen) hk scale
  obtain ⟨u,hu,du⟩ := cd_mul w hd hl
  obtain ⟨r,hr,ur⟩ := cd_mul w hu hL
  have nu := aq_live w du (roc_live w (count_one w) two) (roc_live w ht four)
  have db := op_reassociate w (op_four w two three four) du sixteen
  have zu := aq_quad w db (am_one_right w (cd_axis w hk)) dk (am_one_right w (cd_axis w hu)) scale
  obtain ⟨v,_,dt⟩ := cd_mul w hd ht
  have tu := op_reassociate w (aq_comm w dt (cd_axis w ht)) du (am_compose w dt twelve ds)
  exact ⟨r,hr,aq_live w ur nu nL,op_reassociate w tu ur ji,op_reassociate w zu ur LL⟩

#print axioms op_grid_exponent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
