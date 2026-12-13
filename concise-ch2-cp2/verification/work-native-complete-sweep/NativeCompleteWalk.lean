import NativeHomogeneousDual

/-! Finite walks consume directions. Every step uses the same rule. Stopping means that only an empty incidence row can remain perpendicular to all visited points. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}

def Walk (Q : X → X → Prop) (B : X → Prop) (A : X → X → X → X → Prop)
    (o t : X) (W : X → Prop) (x u : X) :=
  ∀ R : (X → Prop) → X → X → Prop, R (fun _ => True) o t →
    (∀ U y v z w, R U y v → U z → B z → A y z v w →
      R (fun k => U k ∧ Same Q z o k) z w) → R W x u

def Exhausted (Q : X → X → Prop) (W : X → Prop) :=
  ∀ z, W z → Origin Q z

def FullWalk (Q : X → X → Prop) (B : X → Prop) (A : X → X → X → X → Prop)
    (o t u : X) :=
  ∃ W x, Walk Q B A o t W x u ∧ Exhausted Q W

theorem Walk.start : Walk Q B A o t (fun _ => True) o t := fun _ init _ => init

theorem Walk.take (d : Walk Q B A o t W x u) (r : W y) (g : B y) (a : A x y u v) :
    Walk Q B A o t (fun k => W k ∧ Same Q y o k) y v :=
  fun R init step => step _ _ _ _ _ (d R init step) r g a

theorem Walk.restrict (d : Walk Q B A o t W x u) {F : X → Prop}
    (sub : ∀ z, B z → F z) : Walk Q F A o t W x u :=
  d (Walk Q F A o t) .start (fun _ _ _ z _ path w b k => path.take w (sub z b) k)

theorem FullWalk.restrict (d : FullWalk Q B A o t u) {F : X → Prop}
    (sub : ∀ z, B z → F z) : FullWalk Q F A o t u := by
  obtain ⟨_,_,r,w⟩ := d
  exact ⟨_,_,r.restrict sub,w⟩

#print axioms Walk
#print axioms Exhausted
#print axioms FullWalk
#print axioms Walk.start
#print axioms Walk.take
#print axioms Walk.restrict
#print axioms FullWalk.restrict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
