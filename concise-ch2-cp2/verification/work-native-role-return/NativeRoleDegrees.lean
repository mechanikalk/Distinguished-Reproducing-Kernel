import NativeRoleFamily

/-! Each generated power contributes its whole table when it contributes a single diagonal label. -/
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

def ChosenDegree (Q : X → X → Prop) (K : X → X → X → Prop) (e f o j : X) :=
  SuccessorPoint Q e j ∧ ∃ t, AtIndex Q e f o j e e t ∧ K e e t

def PowerUnion (Q : X → X → Prop) (e f o : X) (J : X → Prop) (x y z : X) :=
  ∃ j, J j ∧ AtIndex Q e f o j x y z

def Degrees (Q : X → X → Prop) (e : X) (J : X → Prop) :=
  (∃ j, J j) ∧ ∀ j, J j → SuccessorPoint Q e j

theorem SurveyInput.diagonal_closed (g : SurveyInput Q K e f o) :
    DiagonalClosed Q K e f o := by
  obtain ⟨h,t,two,path,atT⟩ := survey_class g
  have p := g.near.spine
  have a := g.near.anchor
  have eq (w : X) := (atT e e w).trans (at_diagonal p a g.near.abelian two path w)
  have live : Populated K := ⟨e,e,t,(eq t).mpr rfl⟩
  have rebuild : Agree K (Evolve Q e f o (K e e)) := by
    intro x y z
    refine (atT x y z).trans (Iff.trans ?_ (evolve_clock p a two x y z).symm)
    refine ⟨fun v => ⟨t,(eq t).mpr rfl,v⟩,?_⟩
    rintro ⟨w,k,m⟩
    exact (eq w).mp k ▸ m
  have v : Expansion Q K e f o (K e e) :=
    ⟨incidence_of_tests g.near.tests,g.1,live,rebuild⟩
  exact ⟨v,v.tests_iff.mpr g.near.tests⟩

theorem DiagonalClosed.degree_at (g : DiagonalClosed Q K e f o) (k : K e e t) :
    ∃ j, SuccessorPoint Q e j ∧ AtIndex Q e f o j e e t ∧
      ∀ h, Plus Q e f e e h → Agree (AtClock Q e f o h t) (AtIndex Q e f o j) := by
  have p := g.1.spine
  have a := g.1.contact
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  have l := g.clock two k
  obtain ⟨j,m,r⟩ := clock_successor p a g.order two l
  refine ⟨j,m,(degree_diagonal p a g.order two m t).mpr r,?_⟩
  intro b v
  have eq := p.incidence.single p.moves v two
  subst b
  exact clock_index p a g.order two r

theorem DiagonalClosed.degrees (g : DiagonalClosed Q K e f o) :
    Degrees Q e (ChosenDegree Q K e f o) := by
  obtain ⟨_,_,_,k,_⟩ := g.1.path
  obtain ⟨j,m,v,_⟩ := g.degree_at k
  exact ⟨⟨j,m,_,v,k⟩,fun _ k => k.1⟩

theorem DiagonalClosed.member (g : DiagonalClosed Q K e f o) (m : SuccessorPoint Q e j) :
    ChosenDegree Q K e f o j ↔ Subtable (AtIndex Q e f o j) K := by
  have p := g.1.spine
  have a := g.1.contact
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  have w (t : X) := degree_diagonal p a g.order two m t
  constructor
  · rintro ⟨_,t,d,k⟩ x y z l
    exact (g.read two x y z).mpr ⟨t,k,(clock_index p a g.order two ((w t).mp d) x y z).mpr l⟩
  intro sub
  obtain ⟨t,_,r⟩ := successor_clock p a g.order two m
  have hit := (w t).mpr r
  exact ⟨m,t,hit,sub _ _ _ hit⟩

theorem DiagonalClosed.classify (g : DiagonalClosed Q K e f o) :
    Agree K (PowerUnion Q e f o (ChosenDegree Q K e f o)) := by
  intro x y z
  refine ⟨fun val => ?_,fun ⟨_,m,h⟩ => (g.member m.1).mp m x y z h⟩
  have p := g.1.spine
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨t,k,r⟩ := (g.read two x y z).mp val
  obtain ⟨j,m,v,atJ⟩ := g.degree_at k
  exact ⟨j,⟨m,t,v,k⟩,(atJ h two x y z).mp r⟩

#print axioms ChosenDegree
#print axioms PowerUnion
#print axioms Degrees
#print axioms SurveyInput.diagonal_closed
#print axioms DiagonalClosed.degree_at
#print axioms DiagonalClosed.degrees
#print axioms DiagonalClosed.member
#print axioms DiagonalClosed.classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
