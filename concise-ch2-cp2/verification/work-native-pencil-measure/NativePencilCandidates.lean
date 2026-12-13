import NativePencilSource

/-! Recover the common entries of all returning tables from pencil moves and a single diagonal return. -/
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

def PencilCandidate (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  PencilSite Q e f o ∧ Equivalent Q (Participation K) ∧
    Agree K (fun x y z => ∃ h t b, ShiftEntry Q e f o e e h ∧ K e e t ∧
      ShiftEntry Q e f o x y b ∧ PencilTrack Q e f o b h z t) ∧ HasReturn Q K e f o

def PencilCore (Q : X → X → Prop) (e f o x y z : X) :=
  ∀ L, PencilCandidate Q L e f o → L x y z

theorem pencil_candidate_iff :
    PencilCandidate Q K e f o ↔ Alternative Q K e f o := by
  have eq (p : Spine Q e f o) : PencilCandidate Q K e f o ↔ Alternative Q K e f o := by
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
    have step (x y z : X) :
        (∃ h t b, ShiftEntry Q e f o e e h ∧ K e e t ∧ ShiftEntry Q e f o x y b ∧
          PencilTrack Q e f o b h z t) ↔ Evolve Q e f o (K e e) x y z :=
      exists_congr fun h => exists_congr fun t => exists_congr fun b =>
        and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (pencil_track p b h z t)))
    exact ⟨fun r x y z => (r x y z).trans (step x y z),
      fun r x y z => (r x y z).trans (step x y z).symm⟩
  constructor
  · intro g
    obtain ⟨a,b,c,u,m,r,s⟩ := g.1
    have inc := admits_equivalent g.2.1
    have w : WeakSite Q e f o :=
      ⟨a,fun _ => inc.2.1 _ _,b,c,fun {_} => u _,fun {_} => m _,r,s⟩
    obtain ⟨z,k,_⟩ := g.2.2.2
    obtain ⟨_,_,_,⟨_,_,_,_,slide,me,_⟩,_⟩ := (g.2.2.1 e e z).mp k
    exact (eq (w.spine slide me (w.active ⟨e,e,z,k⟩ inc.1))).mp g
  intro g
  exact (eq (alternative_iff.mp g).1.1.1.spine).mpr g

theorem pencil_candidate_exists :
    (∃ K, PencilCandidate Q K e f o) ↔ DualTests Q e f o :=
  (exists_congr fun _ => pencil_candidate_iff).trans alternatives_exist

theorem pencil_core_iff (v : ∃ K, PencilCandidate Q K e f o) :
    Agree (PencilCore Q e f o) (Necessary Q e f o) := by
  intro x y z
  apply Iff.trans _ (necessary_alternatives (pencil_candidate_exists.mp v) x y z).symm
  exact ⟨fun h L g => h L (pencil_candidate_iff.mpr g),
    fun h L g => h L (pencil_candidate_iff.mp g)⟩

#print axioms PencilCandidate
#print axioms PencilCore
#print axioms pencil_candidate_iff
#print axioms pencil_candidate_exists
#print axioms pencil_core_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
