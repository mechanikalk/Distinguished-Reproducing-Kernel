import NativeCellBase

/-! It suffices to compare a cell along just the two distinguished pencils. No axial output condition is imposed on K. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def CrossTest (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) :=
  ∀ x y t, (Radial Q e t ∨ Radial Q f t) → PossibleHit Q K x y t → RequiredHit Q K x y t

def ExtendsCells (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  MotionCore Q e f o ∧ (∃ M, Slide Q f M ∧ M o e) ∧
  Subtable (Recorded Q e f) K ∧ (∀ x y, KernelEdges K x y → Q x y) ∧ CrossTest Q e f K

theorem CellLaws.extends_cells (h : CellLaws Q e f o K) : ExtendsCells Q e f o K :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun x y t _ => h.2.2.2.2 x y t⟩

theorem ExtendsCells.spine (h : ExtendsCells Q e f o K) : Spine Q e f o := by
  refine MotionSketch.spine ⟨h.1,h.2.1,?_⟩
  intro he
  apply Replays.active (e:=e) (f:=f) (o:=o) (Q:=Q) _ he
  refine ⟨h.1,h.2.1,?_⟩
  intro a z _ g v
  have hit := h.2.2.2.1 a e ⟨o,z,h.2.2.1 _ _ _ g,fun y => h.2.2.1 _ _ _ (v y)⟩
  exact (he a (h.1.symm a e hit)).elim

theorem ExtendsCells.pin (h : ExtendsCells Q e f o K) (g : Recorded Q e f x y z)
    (v : K x y w) : z=w := by
  have p := h.spine
  have r := h.2.2.1 _ _ _ g
  obtain ⟨_,_,_,_,a⟩ := g
  have rz := seed_radial p a
  have test (t : X) (b : Radial Q e t ∨ Radial Q f t) : Q z t ↔ Q w t :=
    ⟨fun u => h.2.2.2.2 x y t b ⟨_,r,u⟩ w v,fun u => h.2.2.2.2 x y t b ⟨_,v,u⟩ z r⟩
  have rw := (p.low w).mpr (fun t b => ((p.low z).mp rz t b).trans (test t (.inr b)))
  exact p.axis_unique rz rw (fun t b => test t (.inl b))

theorem ExtendsCells.unique (h : ExtendsCells Q e f o K) (x y : X) :
    ∃ z, K x y z ∧ ∀ w, K x y w → z=w := by
  obtain ⟨z,a⟩ := recorded_total h.spine x y
  exact ⟨_,h.2.2.1 _ _ _ a,fun _ => h.pin a⟩

theorem cross_cells : ExtendsCells Q e f o K ↔ CellLaws Q e f o K := by
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩,CellLaws.extends_cells⟩
  rintro x y t ⟨z,a,r⟩ w b
  obtain ⟨u,_,m⟩ := h.unique x y
  exact ((m z a).symm.trans (m w b)) ▸ r

#print axioms CrossTest
#print axioms ExtendsCells
#print axioms CellLaws.extends_cells
#print axioms ExtendsCells.spine
#print axioms ExtendsCells.pin
#print axioms ExtendsCells.unique
#print axioms cross_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
