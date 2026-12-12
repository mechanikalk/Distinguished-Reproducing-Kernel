import NativePolarCoordinatesTurns

/-! Realize the three incidence graphs by the point group, quarter
turn and reflection of the operator calculus. The choice of functions
is made here, after the relational laws. The grid uses the given
frame throughout. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin AddPoint)
open NativeJointOperatorScalarsCore (PointGroup QuarterTurn)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X} {G H : PointGroup X}

def GridGroup (Q : X → X → Prop) (e f : X) (G : PointGroup X) :=
  (∀ x, Origin Q x ↔ x=G.zero) ∧ ∀ x y z, AddPoint Q e f x y z ↔ z=G.add x y

namespace GridGroup
variable (g : GridGroup Q e f G)
include g

theorem zero : Origin Q G.zero := (g.1 _).mpr rfl

theorem sum (x y : X) : AddPoint Q e f x y (G.add x y) := (g.2 _ _ _).mpr rfl

theorem neg (x y : X) : AddPoint Q e f x y G.zero ↔ y=G.neg x := by
  apply (g.2 _ _ _).trans
  exact ⟨fun h => G.add_left_cancel (h.symm.trans (G.add_neg x).symm),
    fun h => h.symm ▸ (G.add_neg x).symm⟩

theorem unique (h : GridGroup Q e f H) : G=H := by
  have hz : G.zero=H.zero := (h.1 _).mp g.zero
  have ha : G.add=H.add := funext fun a => funext fun b => (h.2 _ _ _).mp (g.sum a b)
  have hn : G.neg=H.neg := by
    apply funext
    intro a
    exact (h.neg _ _).mp (hz ▸ (g.neg a _).mpr rfl)
  cases G
  cases H
  dsimp only at hz ha hn
  cases hz
  cases ha
  cases hn
  rfl

end GridGroup

namespace PencilMoves
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
include p r pr

theorem point_group (hb : ¬ Box Q) :
    ∃ G : PointGroup X, GridGroup Q e f G ∧ ∀ H, GridGroup Q e f H → H=G := by
  obtain ⟨o,ho⟩ := r.origin
  let add (x y : X) := Classical.choose (p.point_add r x y)
  let neg (x : X) := Classical.choose (p.point_solve r x o)
  have sum (x y : X) : AddPoint Q e f x y (add x y) := Classical.choose_spec (p.point_add r x y)
  have inv (x : X) : AddPoint Q e f x (neg x) o := Classical.choose_spec (p.point_solve r x o)
  let G : PointGroup X := {
    zero := o
    add := add
    neg := neg
    add_assoc := fun x y z => p.point_unique r pr hb
      (p.point_assoc r pr hb (sum x y) (sum y z) (sum _ _)) (sum _ _)
    add_comm := fun x y => p.point_unique r pr hb (p.point_comm r (sum x y)) (sum _ _)
    zero_add := fun x => p.point_unique r pr hb (sum o x) (p.point_zero ho x)
    neg_add := fun x => p.point_unique r pr hb (sum (neg x) x) (p.point_comm r (inv x)) }
  have g : GridGroup Q e f G := by
    refine ⟨fun x => ⟨fun h => p.zero_unique h ho,fun h => h.symm ▸ ho⟩,?_⟩
    intro x y z
    exact ⟨fun h => p.point_unique r pr hb h (sum x y),fun eq => eq.symm ▸ sum x y⟩
  exact ⟨G,g,fun _ h => h.unique g⟩

theorem point_actions (hb : ¬ Box Q) (g : GridGroup Q e f G) :
    ∃ (J : QuarterTurn G) (K : NativeJointOperatorReflectionCore.Reflection G J),
      (∀ x y, Turn Q e f x y ↔ y=J.act x) ∧ (∀ x y, Mirror Q e f x y ↔ y=K.act x) := by
  let turn (x : X) := Classical.choose (p.turn_exists r x)
  let mirror (x : X) := Classical.choose (p.mirror_exists r x)
  have ht (x) : Turn Q e f x (turn x) := Classical.choose_spec (p.turn_exists r x)
  have hm (x) : Mirror Q e f x (mirror x) := Classical.choose_spec (p.mirror_exists r x)
  let J : QuarterTurn G := {
    act := turn
    additive := fun x y => p.turn_unique r pr hb (ht _)
      (p.turn_add r pr hb (g.sum x y) (ht x) (ht y) (g.sum _ _))
    square := fun x => (g.neg _ _).mp (p.turn_square r g.zero (ht x) (ht _)) }
  let K : NativeJointOperatorReflectionCore.Reflection G J := {
    act := mirror
    additive := fun x y => p.mirror_unique r pr hb (hm _)
      (p.mirror_add r pr hb (g.sum x y) (hm x) (hm y) (g.sum _ _))
    involutive := fun x => p.mirror_unique r pr hb (hm _) (p.mirror_back (hm x))
    anti_commute := fun x => (g.neg _ _).mp
      (p.point_comm r (p.mirror_turn r g.zero (ht x) (hm x) (hm _) (ht _))) }
  exact ⟨J,K,fun x _ => ⟨fun h => p.turn_unique r pr hb h (ht x),fun e => e.symm ▸ ht x⟩,
    fun x _ => ⟨fun h => p.mirror_unique r pr hb h (hm x),fun e => e.symm ▸ hm x⟩⟩

theorem point_operators (hb : ¬ Box Q) :
    ∃ (G : PointGroup X) (J : QuarterTurn G) (K : NativeJointOperatorReflectionCore.Reflection G J),
      GridGroup Q e f G ∧ (∀ x y, Turn Q e f x y ↔ y=J.act x) ∧
      (∀ x y, Mirror Q e f x y ↔ y=K.act x) := by
  obtain ⟨G,g,_⟩ := p.point_group r pr hb
  obtain ⟨J,K,t,m⟩ := p.point_actions r pr hb g
  exact ⟨G,J,K,g,t,m⟩

end PencilMoves

#print axioms GridGroup
#print axioms GridGroup.neg
#print axioms GridGroup.unique
#print axioms PencilMoves.point_group
#print axioms PencilMoves.point_actions
#print axioms PencilMoves.point_operators
end Concise.NativeIncidenceDiagram
