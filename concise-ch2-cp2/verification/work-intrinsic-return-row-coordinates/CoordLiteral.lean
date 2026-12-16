import CoordEdge
import CoordInput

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

open Concise.ContactInput

theorem ce_literal : edgeReturn Q ↔ ∃ e o f M p, ce_raw Q e o f M p := by
  constructor
  · rintro ⟨e,o,f,M,p,sym,⟨ml,mr,shift⟩,oe,q,nf,split,grid⟩
    refine ⟨e,o,f,M,p,sym,⟨ml,mr,?_⟩,oe,fun x r => q x (rw_line.mpr (rw_align r)),
      nf,?_,?_⟩
    · exact fun nk xu yv s => (rw_same sym).mp (shift nk xu yv ((rw_same sym).mpr s))
    · intro x u xu
      rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,⟨l,n,b⟩,xa,ra⟩⟩
      · exact .inl (rw_hit sym r ut)
      · exact .inr ⟨xe,.inl (rw_line.mp r)⟩
      obtain ⟨w,rw,uw⟩ := rw_hit sym r ut
      exact .inr ⟨xe,.inr ⟨_,_,V,rw,uw,⟨l,n,b⟩,xa,rw_line.mp ra⟩⟩
    intro a r
    rcases grid _ (rw_line.mpr r) with row|⟨H,J,z,⟨h,j,q⟩,ez,za,b,c,d,i,V,W,⟨v,w,t⟩,s⟩
    · exact .inl row
    exact .inr ⟨H,J,z,⟨rw_pair_literal.mp h,rw_pair_literal.mp j,q⟩,ez,za,b,c,d,i,V,W,
      ⟨rw_pair_literal.mp v,rw_pair_literal.mp w,t⟩,s⟩
  rintro ⟨e,o,f,M,p,sym,⟨ml,mr,shift⟩,oe,q,nf,split,grid⟩
  refine ⟨e,o,f,M,p,sym,⟨ml,mr,?_⟩,oe,?_,nf,?_,?_⟩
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
  rcases grid _ (rw_line.mp r) with row|⟨H,J,z,⟨h,j,q⟩,ez,za,b,c,d,i,V,W,⟨v,w,t⟩,s⟩
  · exact .inl row
  exact .inr ⟨H,J,z,⟨rw_pair_literal.mpr h,rw_pair_literal.mpr j,q⟩,ez,za,b,c,d,i,V,W,
    ⟨rw_pair_literal.mpr v,rw_pair_literal.mpr w,t⟩,s⟩

theorem ce_previous : edgeReturn Q ↔ transverse Q := by
  apply Iff.trans ce_literal
  apply Iff.trans _ ixc_literal.symm
  constructor
  · rintro ⟨e,o,f,M,h⟩
    exact ⟨e,o,f,M,ce_iff.mp h⟩
  rintro ⟨e,o,f,M,h⟩
  exact ⟨e,o,f,M,ce_iff.mpr h⟩

theorem ce_rows : edgeReturn Q ↔ rows Q := ce_previous.trans ixc_iff

theorem ce_record {Z : Prop} :
    (∃ e K L, rax_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔
      edgeReturn Q ∧ Z :=
  ixc_record.trans ⟨fun h => ⟨ce_previous.mpr h.1,h.2⟩,fun h => ⟨ce_previous.mp h.1,h.2⟩⟩

#print axioms ce_literal
#print axioms ce_previous
#print axioms ce_rows
#print axioms ce_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
