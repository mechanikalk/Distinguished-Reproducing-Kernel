import BGeCancel
import BGeColumn
import BGeLift
import BGeDiff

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

/-- Undo one retained prime column. The projective count N is the
    clearing factor and p is the factor in the numerator. -/
theorem bge_restore (w : rw_marked Q e o f M D P)
    (df : BOData Q e o F) (dr : BOData Q e o R)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e q)
    (odd : ¬ SameRow Q p q) (box : Box Q e o t p)
    (hN : rc_count Q e o N) (ep : IntrinsicSum Q e p i) (Nt : IntrinsicSum Q N t i)
    (fr : BEFilter Q e o p t F R)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (Nb : am_mul Q e o N b u) (ap : am_mul Q e o a p v)
    (rate : BGeRate Q e o a b R) : BGeRate Q e o v u F := by
  have ht := be_integer w box
  have hu := count_mul w hN hb Nb
  have hv := count_mul w ha hp.1 ap
  obtain ⟨S,ds,gs⟩ := be_square_supply w (ba_ones w) hp.1 hp.2.1 ht
  obtain ⟨H,dh,left⟩ := bge_rel w df (ba_ones w) hu hv
  obtain ⟨T,dt,right⟩ := bge_rel w dr ds hu hv
  have move := bge_filter w hp hu hv df (ba_ones w) dh dr ds left right fr gs
  exact ⟨H,dh,(be_invert w dh dt hp two odd box move).mpr
    (bge_cancel w dr ds dt ha hb hN hp.1 Nb ap rate (bge_column w hp ht ep Nt ds gs) right),
    bge_one w hv left⟩

/-- Each time the omission crosses a divisor pass, restoring that
    pass contributes exactly p/(p-1) at the same prime. -/
theorem bge_pass (w : rw_marked Q e o f M D P)
    (df : BOData Q e o F) (dr : BOData Q e o R)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p)
    (fr : BSpDiff Q e o p F R)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (db : am_mul Q e o d b u) (ap : am_mul Q e o a p v)
    (rate : BGeRate Q e o a b R) : BGeRate Q e o v u F := by
  have hu := count_mul w hd hb db
  have hv := count_mul w ha hp.1 ap
  obtain ⟨S,ds,gs,ones⟩ := bge_ones w hp hd de
  obtain ⟨H,dh,left⟩ := bge_rel w df (ba_ones w) hu hv
  obtain ⟨T,dt,right⟩ := bge_rel w dr ds hu hv
  have move := bge_diff w hp hu hv df (ba_ones w) dh dr ds left right fr gs
  exact ⟨H,dh,bsl_reverse w dh dt hp move
    (bge_cancel w dr ds dt ha hb hd hp.1 db ap rate ones right),bge_one w hv left⟩

#print axioms bge_restore
#print axioms bge_pass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
