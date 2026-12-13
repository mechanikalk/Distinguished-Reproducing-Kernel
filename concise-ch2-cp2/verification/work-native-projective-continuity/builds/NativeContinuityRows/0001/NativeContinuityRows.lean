import NativeContinuitySource

/-! A per-column response determines one common point. Covering axial contacts also ensures that a displaced mirror pair exists. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (m : Mobile Q e f i)
include m

/-- Only the response at the requested column is demanded.
The point witnessing it may depend on the column. -/
def Settled (Q : X → X → Prop) (e : X) :=
  ∀ U, Source Q e U → ∀ a, Radial Q e a →
    ∃ x, Intersects Q e U x ∧ ∀ y, Intersects Q e U y → (Q x a ↔ Q y a)

def Cover (Q : X → X → Prop) (e : X) :=
  ∀ x y, Radial Q e x → Radial Q e y → Q x y → Realized Q e x ∨ Realized Q e y

theorem settled_point (h : Settled Q e) (src : Source Q e U) :
    ∃ x, Intersects Q e U x ∧ ∀ y, Intersects Q e U y → y=x := by
  have axis {z} (g : Intersects Q e U z) : Radial Q e z :=
    map_end_axis m src.2.2 src.2.1 ((intersection_iff m src.2.1 src.2.2).mp g)
  obtain ⟨x,first,_⟩ := h U src e (.inl rfl)
  obtain ⟨_,ho⟩ := m.tests.origin
  refine ⟨x,first,?_⟩
  intro y hy
  apply m.tests.unique ho (axis hy) (axis first)
  intro a ra
  obtain ⟨_,_,one⟩ := h U src a ra
  exact (one y hy).symm.trans (one x first)

theorem settled_iff (turn : Basis.Turning Q e f i) :
    Settled Q e ↔ Basis.SelectedLimits Q e f i := by
  apply Iff.trans _ (limits_unique m turn).symm
  constructor
  · intro h U pr fast live
    have src := (source_iff m turn).mpr ⟨pr,fast,live⟩
    obtain ⟨_,g,one⟩ := settled_point m h src
    have eq := fun {x} => intersection_iff (x:=x) m fast live
    exact ⟨_,eq.mp g,fun _ v => one _ (eq.mpr v)⟩
  · intro h U src a _
    obtain ⟨pr,fast,live⟩ := (source_iff m turn).mp src
    obtain ⟨_,g,one⟩ := h U pr fast live
    refine ⟨_,(intersection_iff m fast live).mpr g,fun y hy => ?_⟩
    obtain rfl := one _ ((intersection_iff m fast live).mp hy)
    exact Iff.rfl

theorem cover_iff (turn : Basis.Turning Q e f j) : Cover Q e ↔ Basis.Coverage Q e j := by
  have eq (x y : X) := or_congr (realized_iff (x:=x) m turn) (realized_iff (x:=y) m turn)
  exact ⟨fun h x y a b c => (eq x y).mp (h x y a b c),
    fun h x y a b c => (eq x y).mpr (h x y a b c)⟩

theorem cover_generator (h : Cover Q e) : ∃ j, Generator Q e j := by
  obtain ⟨_,v,_,rv,_,edge⟩ := (planar_iff.mpr m.plane).anchor
  have get {x} (r : Realized Q e x) : ∃ j, Generator Q e j := by
    obtain ⟨_,⟨⟨_,g,_⟩,_⟩,_⟩ := r
    exact ⟨_,g⟩
  exact (h v e rv (.inl rfl) edge).elim get get

theorem on_turn (turn : Basis.Turning Q e f j) : Mobile Q e f j :=
  mobile_iff.mpr ⟨geometric_iff.mpr turn.panel,(mobile_iff.mp m).2⟩

theorem range_iff : Cover Q e ∧ Settled Q e ↔
    ∃ j, Basis.Turning Q e f j ∧ Basis.Coverage Q e j ∧ Basis.SelectedLimits Q e f j := by
  constructor
  · rintro ⟨cov,h⟩
    obtain ⟨j,g⟩ := cover_generator m cov
    have turn := (generator_iff m).mp g
    exact ⟨j,turn,(cover_iff m turn).mp cov,(settled_iff (on_turn m turn) turn).mp h⟩
  · rintro ⟨_,turn,cov,h⟩
    exact ⟨(cover_iff m turn).mpr cov,(settled_iff (on_turn m turn) turn).mpr h⟩

#print axioms settled_point
#print axioms settled_iff
#print axioms cover_iff
#print axioms cover_generator
#print axioms on_turn
#print axioms range_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
