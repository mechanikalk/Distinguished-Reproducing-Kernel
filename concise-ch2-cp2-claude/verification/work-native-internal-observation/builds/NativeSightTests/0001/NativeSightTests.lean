import NativePencilBook

/-! Common affirmative and containment tests on arbitrary sets of cells. The family may be empty at the outset. -/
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

def Hits (K W : X → X → X → Prop) := ∃ x y z, K x y z ∧ W x y z

def MatchesAll (K : X → X → X → Prop) (R : (X → X → X → Prop) → Prop) :=
  ∀ W, (Hits K W ↔ ∀ L, R L → Hits L W) ∧
    (Subtable K W ↔ ∀ L, R L → Subtable L W)

variable {R : (X → X → X → Prop) → Prop}

theorem MatchesAll.same (m : MatchesAll K R) (r : R L) : Agree K L := by
  have down := (m K).2.mp (fun _ _ _ => id) L r
  intro x y z
  refine ⟨fun k => ?_,down x y z⟩
  obtain ⟨_,_,_,h,rfl,rfl,rfl⟩ := (m (fun a b c => a=x ∧ b=y ∧ c=z)).1.mp
    ⟨x,y,z,k,rfl,rfl,rfl⟩ L r
  exact h

theorem MatchesAll.member (m : MatchesAll K R) (k : K x y z) : ∃ L, R L ∧ L x y z :=
  (m (fun a b c => ∃ L, R L ∧ L a b c)).2.mpr
    (fun L r a b c t => ⟨L,r,t⟩) x y z k

theorem MatchesAll.live (m : MatchesAll K R) (seed : ∀ L, R L → Populated K) : Populated K := by
  have all : ∀ L, R L → Hits L (fun _ _ _ => True) := by
    intro L r
    obtain ⟨x,y,z,k⟩ := seed L r
    exact ⟨x,y,z,(m.same r x y z).mp k,True.intro⟩
  obtain ⟨x,y,z,k,_⟩ := (m _).1.mpr all
  exact ⟨x,y,z,k⟩

theorem MatchesAll.propositions (m : MatchesAll K R) (seed : ∀ L, R L → Populated K)
    (P : (X → X → X → Prop) → Prop) (stable : ∀ A B, Agree A B → P A → P B) :
    P K ↔ ∀ L, R L → P L := by
  obtain ⟨_,_,_,k⟩ := m.live seed
  obtain ⟨L,r,_⟩ := m.member k
  exact ⟨fun h T s => stable K T (m.same s) h,
    fun h => stable L K (fun x y z => (m.same r x y z).symm) (h L r)⟩

theorem matches_all_of_same (one : ∃ L, R L) (same : ∀ L, R L → Agree K L) :
    MatchesAll K R := by
  obtain ⟨A,a⟩ := one
  intro T
  constructor
  · constructor
    · rintro ⟨x,y,z,k,t⟩ B b
      exact ⟨x,y,z,(same B b x y z).mp k,t⟩
    intro h
    obtain ⟨x,y,z,k,t⟩ := h A a
    exact ⟨x,y,z,(same A a x y z).mpr k,t⟩
  exact ⟨fun h B b x y z k => h x y z ((same B b x y z).mpr k),
    fun h x y z k => h A a x y z ((same A a x y z).mp k)⟩

#print axioms Hits
#print axioms MatchesAll
#print axioms MatchesAll.same
#print axioms MatchesAll.member
#print axioms MatchesAll.live
#print axioms MatchesAll.propositions
#print axioms matches_all_of_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
