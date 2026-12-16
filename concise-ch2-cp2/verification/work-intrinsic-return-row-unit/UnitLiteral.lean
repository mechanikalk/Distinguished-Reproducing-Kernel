import UnitCore
import UnitInput

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

theorem un_literal : Concise.ContactInput.unscaled Q ↔ ∃ e, un_at Q e := by
  constructor
  · rintro ⟨e,o,f,M,D,P,sym,⟨ml,mr,shift⟩,oe,q,⟨dl,dr,turn⟩,fe,split,
      ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
    refine ⟨e,o,f,M,D,P,sym,⟨ml,mr,?_⟩,oe,fun x r => q x (rw_line.mpr (rw_align r)),
      ⟨dl,dr,turn⟩,fe,?_,⟨T,i,j,⟨rw_pair_literal.mp p,rw_pair_literal.mp t,pair⟩,ei,je,ne⟩,?_⟩
    · exact fun nk xu yv s => (rw_same sym).mp (shift nk xu yv ((rw_same sym).mpr s))
    · intro x u xu
      rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,⟨l,n,b⟩,xa,ra⟩⟩
      · exact .inl (rw_hit sym r ut)
      · exact .inr ⟨xe,.inl (rw_line.mp r)⟩
      obtain ⟨w,rw,uw⟩ := rw_hit sym r ut
      exact .inr ⟨xe,.inr ⟨_,_,V,rw,uw,⟨l,n,b⟩,xa,rw_line.mp ra⟩⟩
    intro a r
    rcases grid _ (rw_line.mpr r) with row|⟨H,J,z,u,v,⟨h,j,b⟩,rest⟩
    · exact .inl row
    exact .inr ⟨H,J,z,u,v,⟨rw_pair_literal.mp h,rw_pair_literal.mp j,b⟩,rest⟩
  rintro ⟨e,o,f,M,D,P,sym,⟨ml,mr,shift⟩,oe,q,d,fe,split,
    ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
  refine ⟨e,o,f,M,D,P,sym,⟨ml,mr,?_⟩,oe,?_,⟨d.left,d.right,fun a b => d.edge a b⟩,
    fe,?_,⟨T,i,j,⟨rw_pair_literal.mpr p,rw_pair_literal.mpr t,pair⟩,ei,je,ne⟩,?_⟩
  · exact fun nk xu yv s => (rw_same sym).mpr (shift nk xu yv ((rw_same sym).mp s))
  · intro w r fw
    obtain ⟨_,s,h⟩ := rw_hit sym r fw
    exact q _ s h
  · intro x u xu
    rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,b,xa,ra⟩⟩
    · exact .inl ⟨t,rw_line.mpr (rw_align r),ut⟩
    · exact .inr ⟨xe,.inl (rw_line.mpr r)⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,rw_line.mpr (rw_align r),ut,
      ⟨b.left,b.right,fun u v => b.edge u v⟩,xa,rw_line.mpr ra⟩⟩
  intro a r
  rcases grid _ (rw_line.mp r) with row|⟨H,J,z,u,v,⟨h,j,b⟩,rest⟩
  · exact .inl row
  exact .inr ⟨H,J,z,u,v,⟨rw_pair_literal.mpr h,rw_pair_literal.mpr j,b⟩,rest⟩

theorem un_forget (w : rw_marked Q e o f M D P) : un_marked Q e o f M D P := by
  obtain ⟨sym,m,oe,q,d,fe,split,phase,grid⟩ := w
  refine ⟨sym,m,oe,q,d,fe,split,phase,?_⟩
  intro a ra
  rcases grid a ra with ao|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,_,path⟩
  · exact .inl ao
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,path⟩

theorem un_weaken (h : Concise.ContactInput.rows Q) : Concise.ContactInput.unscaled Q := by
  obtain ⟨_,_,_,_,_,_,w⟩ := rw_literal.mp h
  exact un_literal.mpr ⟨_,_,_,_,_,_,un_forget w⟩

#print axioms un_literal
#print axioms un_forget
#print axioms un_weaken
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
