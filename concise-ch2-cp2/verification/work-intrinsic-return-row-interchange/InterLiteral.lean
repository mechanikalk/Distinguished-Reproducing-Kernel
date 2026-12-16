import InterInput
import InterLive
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

theorem ixc_literal : Concise.ContactInput.transverse Q ↔ ∃ e, il_at Q e := by
  constructor
  · rintro ⟨e,o,f,M,P,sym,⟨ml,mr,shift⟩,oe,q,nf,split,
      ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
    refine ⟨e,o,f,M,P,sym,⟨ml,mr,?_⟩,oe,fun x r => q x (rw_line.mpr (rw_align r)),
      nf,?_,⟨T,i,j,⟨rw_pair_literal.mp p,rw_pair_literal.mp t,pair⟩,ei,je,ne⟩,?_⟩
    · exact fun nk xu yv s => (rw_same sym).mp (shift nk xu yv ((rw_same sym).mpr s))
    · intro x u xu
      rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,⟨l,n,b⟩,xa,ra⟩⟩
      · exact .inl (rw_hit sym r ut)
      · exact .inr ⟨xe,.inl (rw_line.mp r)⟩
      obtain ⟨w,rw,uw⟩ := rw_hit sym r ut
      exact .inr ⟨xe,.inr ⟨_,_,V,rw,uw,⟨l,n,b⟩,xa,rw_line.mp ra⟩⟩
    intro a r
    rcases grid _ (rw_line.mpr r) with row|⟨H,J,z,⟨h,j,b⟩,rest⟩
    · exact .inl row
    exact .inr ⟨H,J,z,⟨rw_pair_literal.mp h,rw_pair_literal.mp j,b⟩,rest⟩
  rintro ⟨e,o,f,M,P,sym,⟨ml,mr,shift⟩,oe,q,nf,split,
    ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
  refine ⟨e,o,f,M,P,sym,⟨ml,mr,?_⟩,oe,?_,nf,?_,⟨T,i,j,⟨rw_pair_literal.mpr p,rw_pair_literal.mpr t,pair⟩,ei,je,ne⟩,?_⟩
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
  rcases grid _ (rw_line.mp r) with row|⟨H,J,z,⟨h,j,b⟩,rest⟩
  · exact .inl row
  exact .inr ⟨H,J,z,⟨rw_pair_literal.mpr h,rw_pair_literal.mpr j,b⟩,rest⟩


/-- Every older witness already provides a nonblank transverse direction. -/
theorem ixc_drop (w : un_marked Q e o f M D P) : il_raw Q e o f M P := by
  have step := un_step w
  obtain ⟨sym,m,oe,q,d,fe,split,phase,grid⟩ := w
  refine ⟨sym,m,oe,q,fun h => pmx_live sym step ((d.origin fe).mp h),split,phase,?_⟩
  intro a ra
  rcases grid a ra with ao|⟨H,J,i,_,_,p,ei,ia,_,_,_,path⟩
  · exact .inl ao
  exact .inr ⟨H,J,i,p,ei,ia,path⟩

theorem ixc_weaken (h : Concise.ContactInput.unscaled Q) : Concise.ContactInput.transverse Q := by
  obtain ⟨_,_,_,_,_,_,w⟩ := un_literal.mp h
  exact ixc_literal.mpr ⟨_,_,_,_,_,ixc_drop w⟩

#print axioms ixc_literal
#print axioms ixc_drop
#print axioms ixc_weaken
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
