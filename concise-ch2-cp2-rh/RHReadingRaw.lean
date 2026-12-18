import RHRepeatForce
import RHRepeatTable

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q : X → X → Prop} {e a x y u v : X}

/-- Read a cell at the reference row. A nonblank reading requires
    a positive test of the cell. All tests come from Q itself. -/
def RawRead (Q : X → X → Prop) (e x y a : X) : Prop :=
  Contact.A Q e a ∧ Contact.Match Q x y e a ∧
    (Origin Q a ∨ ∃ H G i, Contact.Paired Q H G ∧ H x i ∧ Q i y)

/-- A hit on a reported value rules out the blank alternative in
    the reading that produced it. -/
theorem raw_detect (read : RawRead Q e x y v)
    (hit : ∃ H G i, Contact.Paired Q H G ∧ H v i ∧ Q i u) :
    ∃ H G i, Contact.Paired Q H G ∧ H x i ∧ Q i y := by
  rcases read.2.2 with blank|test
  · obtain ⟨H,G,i,p,vi,iu⟩ := hit
    exact ((sc_origin (repeat_paired.mp p) vi).mp blank u iu).elim
  exact test

/-- The direction consists exactly of the readings of opposite
    readings. Even a blank name occurs, via its own diagonal cell. -/
theorem raw_reproduce (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    Contact.Reproduce Q e ↔ ∀ a, Contact.A Q e a ↔
      ∃ x y u v, RawRead Q e x y u ∧ RawRead Q e y x v ∧ RawRead Q e v u a := by
  constructor
  · intro run a
    refine ⟨?_,fun ⟨_,_,_,_,_,_,read⟩ => read.1⟩
    intro ea
    rcases run a ea with blank|⟨x,y,u,v,eu,ev,xy,yx,read,hit⟩
    · have self : RawRead Q e a a a :=
        ⟨ea,fun _ _ _ i j _ _ =>
          ⟨fun h => (blank i (sym _ _ h)).elim,fun h => (blank j (sym _ _ h)).elim⟩,
          .inl blank⟩
      exact ⟨a,a,a,a,self,self,self⟩
    obtain ⟨H,G,p,hu,gv⟩ := repeat_legs sym loop eu ev xy yx hit
    obtain ⟨z,ez⟩ := p.2.1.1 e
    have g := sc_swap sym p
    have vu : RawRead Q e v u a :=
      ⟨ea,fun A B q i j vi ej => (read A B q j i ej vi).symm,
        .inr ⟨_,_,z,repeat_paired.mpr (sc_join g g),⟨e,gv,ez⟩,sym _ _ ((p.2.2 hu ez).mp loop)⟩⟩
    refine ⟨x,y,u,v,⟨eu,xy,.inr ?_⟩,⟨ev,yx,.inr hit⟩,vu⟩
    obtain ⟨A,B,i,q,yi,ix⟩ := hit
    obtain ⟨j,jx⟩ := q.2.1.2.1 x
    exact ⟨_,_,j,repeat_paired.mpr (rb_shift_back (sc_swap sym (repeat_paired.mp q))),
      jx,sym _ _ ((q.2.2 yi jx).mpr ix)⟩
  intro fixed a ea
  obtain ⟨x,y,u,v,left,right,last⟩ := (fixed a).mp ea
  rcases last.2.2 with blank|hit
  · exact .inl blank
  exact .inr ⟨x,y,u,v,left.1,right.1,left.2.1,right.2.1,
    fun A B q i j ei vj => (last.2.1 A B q j i vj ei).symm,raw_detect right hit⟩

#print axioms RawRead
#print axioms raw_detect
#print axioms raw_reproduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
