import NativeRoleProfile

/-! Incidence read in both orders on observed label classes. This is the least symmetric extension respecting their occurrence profiles. -/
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

def Participation (K : X → X → X → Prop) (x y : X) :=
  ∃ u v, Role K x u ∧ Role K y v ∧ (KernelEdges K u v ∨ KernelEdges K v u)

def AdmitsRoles (Q : X → X → Prop) (K : X → X → X → Prop) :=
  (∀ x y, KernelEdges K x y → Q x y) ∧ (∀ x y, Q x y → Q y x) ∧
    ∀ {x y}, Role K x y → SameRow Q x y

theorem participate (h : KernelEdges K x y) : Participation K x y :=
  ⟨x,y,.inl rfl,.inl rfl,.inl h⟩

theorem participate_reverse (h : Participation K x y) : Participation K y x := by
  obtain ⟨u,v,r,s,j⟩ := h
  exact ⟨v,u,s,r,j.symm⟩

theorem Role.participates (r : Role K x y) : SameRow (Participation K) x y := by
  intro z
  constructor
  · rintro ⟨u,v,a,b,h⟩
    exact ⟨u,v,r.symm.trans a,b,h⟩
  rintro ⟨u,v,a,b,h⟩
  exact ⟨u,v,r.trans a,b,h⟩

theorem admits_participation (K : X → X → X → Prop) : AdmitsRoles (Participation K) K :=
  ⟨fun _ _ => participate,fun _ _ => participate_reverse,fun r => r.participates⟩

theorem AdmitsRoles.least (g : AdmitsRoles Q K) (h : Participation K x y) : Q x y := by
  obtain ⟨u,v,r,s,w⟩ := h
  have flip := g.2.1
  have q : Q u v := w.elim (g.1 u v) (fun t => flip _ _ (g.1 _ _ t))
  exact (g.2.2 r y).mpr (flip _ _ ((g.2.2 s u).mpr (flip _ _ q)))

theorem participation_exact (sy : ∀ x y, KernelEdges K x y → KernelEdges K y x)
    (one : ∀ a b u v, K a b u → K a b v → u=v) :
    Equivalent (Participation K) (KernelEdges K) := by
  have a : AdmitsRoles (KernelEdges K) K := by
    refine ⟨fun _ _ h => h,sy,?_⟩
    intro u v r
    obtain rfl := r.unique one
    exact fun _ => Iff.rfl
  exact fun _ _ => ⟨a.least,participate⟩

#print axioms Participation
#print axioms AdmitsRoles
#print axioms participate
#print axioms participate_reverse
#print axioms Role.participates
#print axioms admits_participation
#print axioms AdmitsRoles.least
#print axioms participation_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
