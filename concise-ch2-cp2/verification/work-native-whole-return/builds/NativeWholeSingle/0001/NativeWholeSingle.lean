import NativeWholeRecovery
import NativeWholeColumn

/-! A single shared edge suffices to recover every edge, both comparison readings, and a fixed point whose symmetries are exactly the probe symmetries. -/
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
variable {G F H : (X → X → Prop) → Prop}

def SharedEdge (Q : X → X → Prop) (e f o : X) :=
  IncidenceSite Q e f o ∧ ∃ M x, Slide Q f M ∧ M o e ∧ M x o ∧
    KernelEdges (Recompute Q (ProbeSymmetry Q) e f o) x e ∧ Q x e

theorem shared_iff : SharedEdge Q e f o ↔ ∃ K, Reproduces K e f o ∧ Equivalent Q (KernelEdges K) :=
  single_contact_iff.trans feedback_exists.symm

theorem SharedEdge.full (g : SharedEdge Q e f o) :
    let K := Recompute Q (ProbeSymmetry Q) e f o
    Equivalent Q (KernelEdges K) ∧ Reproduces K e f o ∧
    (∀ D, Transport K D ↔ ProbeSymmetry Q D) ∧
    Agree (Recompute Q (Transport K) e f o) K ∧
    ∀ L, Reproduces L e f o → Equivalent Q (KernelEdges L) → Agree L K := by
  have d := single_contact_iff.mp g
  have eq := recompute_renew d
  have s := survey_change (renew_output d).1 (fun x y z => (eq x y z).symm)
  have fixed := reproduces_iff.mpr (s.near.datum ((renew_fixed s).mp eq))
  exact ⟨s.near.edges,fixed,s.symmetries,recompute_congr s.symmetries,
    fun _ r l => (feedback_unique r fixed
      (fun x y => (l x y).symm.trans (s.near.edges x y))).2⟩

theorem SharedEdge.decode (g : SharedEdge Q e f o) :
    let K := Recompute Q (ProbeSymmetry Q) e f o
    ShearArithmetic Q e f ∧
    ∀ L, ProjectionTable Q e f o L →
      ShearDecoder L Q e f o ∧ Agree (TableReturn L) L ∧
      Agree (GraphKernel L true) K ∧ Agree (GraphKernel L false) (ReverseValue Q e K) := by
  have d := single_contact_iff.mp g
  have eq := recompute_renew d
  refine ⟨(measured_iff.mpr d).arithmetic,?_⟩
  intro L v
  obtain ⟨a,b,c,h⟩ := projection_decoder d v
  exact ⟨a,b,fun x y z => (c x y z).trans (eq x y z).symm,fun x y z =>
    (h x y z).trans (exists_congr fun _ => and_congr Iff.rfl
      (exists_congr fun _ => and_congr (eq _ _ _).symm Iff.rfl))⟩

#print axioms SharedEdge
#print axioms shared_iff
#print axioms SharedEdge.full
#print axioms SharedEdge.decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
