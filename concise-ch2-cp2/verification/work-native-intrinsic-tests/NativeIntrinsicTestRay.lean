import NativeIntrinsicTestOffset
import NativeIntrinsicTestTransport

/-! Only the rows with first argument on the distinguished ray are calibrated. Away from those rows the comparisons are propagated by the symmetries of the directed responses. -/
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

def RayRead (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) :=
  (∀ x, Radial Q e x → ∀ y, ∃ z, A x y z) ∧
  (∀ x, Radial Q e x → ∀ y z, A x y z → ∃ q t, RowMeasure Q e f o x y q t ∧
    ((A x x o ∧ z=q) ∨ (A x x e ∧ z=t))) ∧
  ∀ x, Radial Q e x → ∀ a b, A x x a → A x x b → a=b

def CarryRead (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) :=
  ∀ D, Transport (DrawFactor Q e f o) D → Transport A D

theorem ray_observe (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    RayRead Q e f o A ∧ CarryRead Q e f o A := by
  obtain ⟨a,b,c⟩ := graph_local h vA
  exact ⟨⟨fun x _ => a x,fun x _ => b x,fun x _ => c x⟩,
    fun _ t => form_to_reading h vA ((transport_labels (drawn_form h.spine)).mp t)⟩

theorem ray_measure (h : FactorGeometry Q e f o) (d : Transport (Projective.form Q e true) D)
    (l : D x u) (r : D y v) (q t : X) :
    RowMeasure Q e f o x y q t ↔ RowMeasure Q e f o u v q t := by
  have eq := row_factor h.spine h.anchor
  have b {x y u v} (a : D x u) (k : D y v) (z : X) :
      RowFactor Q e f o x y z ↔ RowFactor Q e f o u v z :=
    (eq _ _ _).trans ((d.2.2 a k z).trans (eq _ _ _).symm)
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  exact and_congr (b l l _) (and_congr (b r r _)
    (and_congr (b l r _) (and_congr (b r l _) Iff.rfl)))

theorem ray_extend (h : FactorGeometry Q e f o)
    (ray : RayRead Q e f o A) (move : CarryRead Q e f o A) : LocalRead Q e f o A := by
  have bring (x : X) : ∃ D u, Transport (Projective.form Q e true) D ∧ D x u ∧
      Radial Q e u ∧ Transport A D := by
    obtain ⟨_,_,d,r,k,_⟩ := axes_move h.spine h.anchor x
    exact ⟨_,_,d,r,k,move _ ((transport_labels (drawn_form h.spine)).mpr d)⟩
  refine ⟨?_,?_,?_⟩
  · intro x y
    obtain ⟨_,_,d,l,k,b⟩ := bring x
    obtain ⟨v,r⟩ := d.1 y
    exact (exists_congr fun _ => b.2.2 l r _).mpr (ray.1 _ k v)
  · intro x y z val
    obtain ⟨_,_,d,l,k,b⟩ := bring x
    obtain ⟨v,r⟩ := d.1 y
    obtain ⟨q,t,m,w⟩ := ray.2.1 _ k _ _ ((b.2.2 l r _).mp val)
    exact ⟨q,t,(ray_measure h d l r q t).mpr m,w.imp
      (fun g => ⟨(b.2.2 l l _).mpr g.1,g.2⟩) (fun g => ⟨(b.2.2 l l _).mpr g.1,g.2⟩)⟩
  intro x a z u w
  obtain ⟨_,_,_,l,k,b⟩ := bring x
  exact ray.2.2 _ k _ _ ((b.2.2 l l _).mp u) ((b.2.2 l l _).mp w)

#print axioms RayRead
#print axioms CarryRead
#print axioms ray_observe
#print axioms ray_measure
#print axioms ray_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
