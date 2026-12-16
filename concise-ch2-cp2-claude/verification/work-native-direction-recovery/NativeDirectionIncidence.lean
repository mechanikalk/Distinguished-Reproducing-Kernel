import NativeBasisDual

/-! Symmetry of the incidence relation and an unmarked test on rays.
A motion is any total correspondence covering both sides and preserving
incidence. It need not preserve the numerical labels of a kernel. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

variable {A K : X → X → X → Prop} {S : X → X → Prop}

def Normalized (Q : X → X → Prop) (u : X) :=
  ∃ z v, Origin Q z ∧ IntrinsicSum Q v u z ∧ Q v u

def HasUnit (Q : X → X → Prop) (x : X) :=
  ∃ u, Radial Q u x ∧ Normalized Q u

def AllRays (Q : X → X → Prop) := ∀ x, HasUnit Q x

def ColumnRays (Q : X → X → Prop) (e : X) :=
  ∀ x, Same Q e e x → HasUnit Q x

def ReachesLine (Q : X → X → Prop) (e x : X) :=
  ∃ S y, Bridge Q Q S ∧ S x y ∧ Radial Q e y

def Sweep (Q : X → X → Prop) (e : X) :=
  ∀ x, Same Q e e x → ReachesLine Q e x

def Transitive (Q : X → X → Prop) (e : X) := ∀ x, ReachesLine Q e x

theorem swap_radial (r : Radial Q x y) : Radial Q y x :=
  r.elim (fun eq => .inl eq.symm) (fun n => .inr fun ⟨z,h,k⟩ => n ⟨z,k,h⟩)

theorem normalized_transport (b : Bridge Q P S) (sx : S x y)
    (n : Normalized Q x) : Normalized P y := by
  obtain ⟨z,v,hz,g,h⟩ := n
  obtain ⟨_,sv⟩ := b.left v
  obtain ⟨_,sz⟩ := b.left z
  exact ⟨_,_,(b.origin sz).mp hz,(b.intrinsic sv sx sz).mp g,(b.edge sv sx).mp h⟩

theorem pull_unit (one : Normalized Q e) (reach : ReachesLine Q e x) :
    HasUnit Q x := by
  obtain ⟨_,_,b,sx,ry⟩ := reach
  obtain ⟨u,su,_,ru⟩ := b.flip.ray sx (swap_radial ry)
  exact ⟨u,swap_radial ru,normalized_transport b.flip su one⟩

theorem Sweep.rays (d : Sweep Q e) (unit : Normalized Q e) : ColumnRays Q e :=
  fun x col => pull_unit unit (d x col)

theorem relabel_directions (d : Directions Q e) : Transitive Q e := by
  intro x
  obtain ⟨g,r⟩ := d x
  refine ⟨fun a b => g.send a=b,g.send x,⟨fun a => ⟨_,rfl⟩,g.onto,?_⟩,rfl,r⟩
  rintro a b _ _ rfl rfl
  exact g.respects a b

theorem relabel_sweep (d : Directions Q e) : Sweep Q e := fun x _ => relabel_directions d x

theorem all_transfer (s : Equivalent Q P) (r : AllRays Q) : AllRays P := by
  intro x
  obtain ⟨u,d,z,v,hz,g,h⟩ := r x
  exact ⟨u,(s.radial _ _).mp d,z,v,(s.origin _).mp hz,(s.sum _ _ _).mp g,(s _ _).mp h⟩

theorem line_transfer (s : Equivalent Q P) (r : ReachesLine Q e x) : ReachesLine P e x := by
  obtain ⟨S,y,g,h,d⟩ := r
  exact ⟨S,y,⟨g.left,g.right,fun a b => (s _ _).symm.trans ((g.edge a b).trans (s _ _))⟩,
    h,(s.radial _ _).mp d⟩

theorem sweep_transfer (s : Equivalent Q P) (r : Sweep Q e) : Sweep P e :=
  fun x g => line_transfer s (r x ((s.same _ _ _).mpr g))

variable (p : ReciprocalPanel Q e f i)
include p

theorem unit_iff : Normalized Q u ↔ Pairing Q e f u u e := by
  constructor
  · rintro ⟨o,_,ho,g,h⟩
    exact (p.opposite_pair ho ((p.incidence.intrinsic_sum p.movements _ _ _).mpr g) _).mp h
  · intro pair
    obtain ⟨o,ho⟩ := p.reflection.origin
    obtain ⟨v,k⟩ := p.moves.point_solve p.reflection u o
    have add := p.moves.point_comm p.reflection k
    exact ⟨o,v,ho,(p.incidence.intrinsic_sum p.movements _ _ _).mp add,
      (p.opposite_pair ho add u).mpr pair⟩

theorem normalized_unit : Normalized Q e :=
  (unit_iff p).mpr (p.moves.unit_pairing p.reflection)

theorem bridge_of_pair (act : PairAction Q e f S) : Bridge Q Q S := by
  refine ⟨act.total,act.onto,?_⟩
  intro x y u v sx sy
  obtain ⟨z,g⟩ := p.moves.pairing_exists p.reflection p.projection x y
  exact (p.toPanel.edge g).trans (p.toPanel.edge ((act.pairing sx sy z).mp g)).symm

#print axioms AllRays
#print axioms Sweep
#print axioms pull_unit
#print axioms relabel_directions
#print axioms normalized_unit
#print axioms bridge_of_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
