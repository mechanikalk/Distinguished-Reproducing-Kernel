import NativeRoleLoop
import NativeRoleEdges
import NativeRoleSupport

/-! A single incident pair is sufficient. Compare its live label with all the labels having the same occurrence profile. -/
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

def Recognized (K : X → X → X → Prop) (Q : X → X → Prop) :=
  ∃ a b, Q a b ∧ LabelUse K b ∧ ∀ u, CoLabel K b u → Q a u

theorem Expansion.order_at (g : Expansion Q K e f o B) (k : LabelUse K b)
    (hit : Q a b) (test : ∀ u, CoLabel K b u → Q a u) : Abelian Q e f := by
  have p := g.spine
  have rb := g.label_axis k
  apply pin_at_abelian p rb (fun zero => zero a (p.symmetric hit))
  intro u loop
  have same := g.profile loop
  have ru := g.label_axis (z:=u) (by
    obtain ⟨i,j,q⟩ := k
    exact ⟨i,j,(same i j).mp q⟩)
  have nb : ¬ Origin Q b := fun zero => zero a (p.symmetric hit)
  rcases (p.pencil rb nb u).mpr ru with h|no
  · exact h.symm
  exact (no ⟨a,p.symmetric hit,p.symmetric (test u same)⟩).elim

theorem Expansion.recognizes (g : Expansion Q K e f o B)
    (a : ∀ {x y}, Role K x y → SameRow Q x y) : Recognized K Q := by
  obtain ⟨_,v,_,_,_,hit⟩ := g.contact
  have use : LabelUse K e := ⟨o,e,g.unit e⟩
  exact ⟨v,e,hit,use,fun z r =>
    g.spine.symmetric ((a (.inr ⟨use,r⟩) v).mp (g.spine.symmetric hit))⟩

theorem Expansion.recognized_iff (g : Expansion Q K e f o B) :
    Recognized K Q ↔ Abelian Q e f := by
  refine ⟨fun ⟨_,_,hit,k,h⟩ => g.order_at k hit h,fun c => ?_⟩
  obtain ⟨_,v,_,_,_,hit⟩ := g.contact
  refine ⟨v,e,hit,⟨o,e,g.unit e⟩,?_⟩
  intro u s
  have l := (g.origin_loop e u).mp ((g.unit_profile e u).mpr s)
  exact (panel_pin_iff g.spine).mpr c u l ▸ hit

theorem Expansion.tests_iff (g : Expansion Q K e f o B) :
    Recognized K Q ↔ DualTests Q e f o := by
  refine g.recognized_iff.trans ⟨fun c => ?_,fun v =>
    (dilation_abelian g.spine g.contact).mp v.2⟩
  exact ⟨plane_tests (spine_geometry g.spine g.contact),
    (dilation_abelian g.spine g.contact).mpr c⟩

theorem Expansion.role_tests (g : Expansion Q K e f o B)
    (a : AdmitsRoles Q K) : DualTests Q e f o :=
  g.tests_iff.mp (g.recognizes a.2.2)

#print axioms Recognized
#print axioms Expansion.order_at
#print axioms Expansion.recognizes
#print axioms Expansion.recognized_iff
#print axioms Expansion.tests_iff
#print axioms Expansion.role_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
