import NativeTransposeCells

/-! The pivot column supplies the representatives used in resolution. Only tests at reachable radial probes enter the distinguishing condition. -/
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

def OpenColumn (Q : X → X → Prop) (e f o : X) :=
  ∀ x, ∃ z, MovementCell Q e f o x e z

theorem orbit_reach (ho : Origin Q o) (pin : Distinguished Q e f o)
    (col : OpenColumn Q e f o) (r : Radial Q e x) : ImagePoint Q e o x := by
  obtain ⟨_,v⟩ := col x
  obtain ⟨_,i,t,q,m⟩ := cell_projection ho v
  exact (pin x _ (.inr r) t q i (fun _ h g => (m _ h g).symm)).symm ▸ i

theorem orbit_resolution (ho : Origin Q o) (no : ∀ x, ¬ Q x o)
    (pin : Distinguished Q e f o) (col : OpenColumn Q e f o) :
    Resolve Q e f o := by
  intro x
  obtain ⟨_,v⟩ := col x
  obtain ⟨a,i,r,q,m⟩ := cell_projection ho v
  refine ⟨a,i,?_,fun b k l => pin b a (.inl k) r q i (fun _ h g =>
    (l _ h).trans (m _ h g).symm)⟩
  intro t h
  rcases orbit_reach ho pin col h with rfl|w
  · exact ⟨fun v => (no _ v).elim,fun v => (no _ v).elim⟩
  exact m _ h w

theorem reverse_images (ho : Origin Q o)
    (r : ∀ {a x}, ImagePoint Q e o a → Q a x → Q x a)
    (t : Rotation Q e o) (x : X) : ¬ Q x o := by
  intro k
  obtain ⟨_,_,m,b,i,_⟩ := t x
  obtain ⟨_,v⟩ := m.left o
  exact (m.origin v).mp ho _ (r i ((m.edge b v).mp k))

theorem column_core (ho : Origin Q o) (pin : Distinguished Q e f o)
    (r : ∀ {a x}, ImagePoint Q e o a → Q a x → Q x a) (ex : ExchangeAxes Q e f)
    (t : Rotation Q e o) (col : OpenColumn Q e f o) : MotionCore Q e f o :=
  ⟨ho,r,ex,t,orbit_resolution ho (reverse_images ho r t) pin col⟩

theorem column_spine (ho : Origin Q o) (pin : Distinguished Q e f o)
    (r : ∀ {a x}, ImagePoint Q e o a → Q a x → Q x a) (ex : ExchangeAxes Q e f)
    (t : Rotation Q e o) (col : OpenColumn Q e f o)
    (v : MovementCell Q e f o x y o) (k : Q x y) : Spine Q e f o :=
  let d := column_core ho pin r ex t col
  movement_zero d (d.active ⟨_,_,k⟩) v

#print axioms OpenColumn
#print axioms orbit_reach
#print axioms orbit_resolution
#print axioms reverse_images
#print axioms column_core
#print axioms column_spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
