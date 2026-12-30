import BLongCell
import BLongJoin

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- On the actual signed row, let n=r², a=r-1. If z is the part
    from spacings greater than r, y the double total through a, v'
    the cleared reciprocal double total through a and h the first
    absolute prefix through r, then
       |2 l z + n l y - n r v'| ≤ 2 n l h.
    Neither entry in the difference has been replaced by a magnitude. -/
theorem blong_balance (w : rw_marked Q e o f M D P) {v' : X}
    (data : BOData Q e o G) (ha : rc_count Q e o a) (ar : IntrinsicSum Q a e r)
    (rr : am_mul Q e o r r n) (hl : rc_count Q e o l) (cover : BACovers Q e o r l)
    (tail : BOScan Q e o (BLAt Q e o (BLongAfter Q e o r) G n) o r z)
    (scan : BOTotal Q e o G a y) (mean : BOTotal Q e o (BSpSlice Q e o G l) a v')
    (size : BOScan Q e o (BSmSize Q e o G) o r h)
    (ll : IntrinsicSum Q l l c) (nl : am_mul Q e o n l p)
    (nr : am_mul Q e o n r t) (nc : am_mul Q e o n c g)
    (cz : am_mul Q e o c z x) (py' : am_mul Q e o p y u) (tv : am_mul Q e o t v' v)
    (gh : am_mul Q e o g h b) (xu : IntrinsicSum Q x u j) : BCnGap Q e o j v b := by
  have hr := rc_succ ha ar
  have hn := count_mul w hr hr rr
  have hc := count_add w hl hl ll
  refine blong_join w hc (count_mul w hn hl nl) (count_mul w hn hr nr)
    (count_mul w hn hc nc) ?_ tail (blong_ramp w data ha ar scan)
    (blong_mean w data ha ar hl cover mean) size cz py' tv gh xu
  intro d d₁ d₂ d₃ x y z h a b v u j
  exact blong_cell w data hr (roc_live w ha ar) rr hl ll nl nr nc

#print axioms blong_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
