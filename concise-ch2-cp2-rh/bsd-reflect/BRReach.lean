import BRPull
import BRList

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

theorem br_reach (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b)
    (loop : BRLoop Q e o n c) (seed : BJPoint Q e o c n j) (nj : ¬ SameRow Q j o)
    (bj : am_mul Q e o b j Y) (hx : am_mul Q e o h x a) (bu : am_mul Q e o b U A) :
    BHReach Q e o n j c x U ↔ BHReach Q e o d Y k a A := by
  have hn := ch.2.2.2.2.1
  have live := aq_live w bj (br_units w ch).2.2.2 nj
  constructor
  · intro old S closed start
    have begin' := br_start w ch (br_turn w ch loop) seed hn bj live closed start
    exact old _ (br_pull w ch closed) begin' a A hx bu
  intro new S closed start
  obtain ⟨s,t,u,inv,horiz,vert⟩ := br_inverse w ch
  have begin' := br_start w inv loop (br_send w ch hn bj seed)
    ((horiz n d).mp hn) ((vert j Y).mp bj) nj closed start
  exact new _ (br_pull w inv closed) begin' x U ((horiz x a).mp hx) ((vert U A).mp bu)

/-- A finite list in the new coordinates pulls back to a finite list.
    No function selecting representatives for all rows is needed. -/
theorem br_escape (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b)
    (loop : BRLoop Q e o n c) (gen : BHOne Q e o n j c W)
    (nj : ¬ SameRow Q j o) (bj : am_mul Q e o b j Y)
    {I : X → Prop} {H₀ : (X → X → Prop) → X → Prop} (idx : IndexSum Q o I H₀)
    (rat : ∀ a, I a → ZRational Q e o a) :
    ∃ a A, BJPoint Q e o k a A ∧ BHReach Q e o d Y k a A ∧ ∀ v, I v → ¬ SameRow Q a v := by
  obtain ⟨hh,nh,hb,_⟩ := br_units w ch
  obtain ⟨S,F,prev,good,cover⟩ := br_list w hh nh idx rat
  obtain ⟨x,U,pt,hit,out⟩ := gen.2.2.2.2.2.2 S F prev good
  obtain ⟨a,hx,_⟩ := am_total w (zr_axis w hh) x
  obtain ⟨A,bu,_⟩ := am_total w (zr_axis w hb) U
  refine ⟨a,A,br_send w ch hx bu pt,(br_reach w ch loop gen.2.1 nj bj hx bu).mp hit,?_⟩
  intro v listed eq
  obtain ⟨t,st,ht⟩ := cover v listed
  exact out t st ((am_cancel w nh hx ht).mpr eq)

#print axioms br_reach
#print axioms br_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
