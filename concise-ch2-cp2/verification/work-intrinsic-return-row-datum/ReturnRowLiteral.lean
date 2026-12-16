import ReturnRowAcross
import ReturnRowInput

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
theorem rw_line :
    (SameRow Q k x ∨ ¬ ∃ z, Q k z ∧ Q x z) ↔ Aligned Q k x := by
  constructor
  · rintro (row|off)
    · exact ⟨k,.inl rfl,row⟩
    exact rw_align (.inr off)
  rintro ⟨a,r|off,row⟩
  · subst a
    exact .inl row
  exact .inr (fun ⟨z,kz,xz⟩ => off ⟨z,kz,(row z).mpr xz⟩)

theorem rw_column (sym : ∀ x y, Q x y → Q y x) (h : SameRow Q a b) :
    Q x a ↔ Q x b :=
  ⟨fun k => sym _ _ ((h _).mp (sym _ _ k)),fun k => sym _ _ ((h _).mpr (sym _ _ k))⟩

theorem rw_same (sym : ∀ x y, Q x y → Q y x) :
    (∀ w, (SameRow Q k w ∨ ¬ ∃ z, Q k z ∧ Q w z) → (Q x w ↔ Q y w)) ↔ Same Q k x y := by
  refine ⟨fun h w r => h w (rw_line.mpr (rw_align r)),?_⟩
  intro h w r
  obtain ⟨a,ra,row⟩ := rw_line.mp r
  exact (rw_column sym row).symm.trans ((h a ra).trans (rw_column sym row))

theorem rw_pair_literal :
    ((∀ x, ∃ y, H x y) ∧ (∀ y, ∃ x, H x y) ∧ ∀ {x y}, H x y → ∀ k,
      (SameRow Q k x ∨ ¬ ∃ z, Q k z ∧ Q x z) ↔
      (SameRow Q k y ∨ ¬ ∃ z, Q k z ∧ Q y z)) ↔ LineMotion Q H :=
  and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h _ _ m k => rw_line.symm.trans ((h m k).trans rw_line),
     fun h _ _ m k => rw_line.trans ((h m k).trans rw_line.symm)⟩)

theorem rw_hit (sym : ∀ x y, Q x y → Q y x)
    (a : SameRow Q k t ∨ ¬ ∃ z, Q k z ∧ Q t z) (ut : Q u t) :
    ∃ t, Radial Q k t ∧ Q u t := by
  obtain ⟨w,r,row⟩ := rw_line.mp a
  exact ⟨w,r,(rw_column sym row).mpr ut⟩

theorem rw_literal : Concise.ContactInput.rows Q ↔ ∃ e, rw_at Q e := by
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

theorem rw_natural (d : Bridge Q R F) : Concise.ContactInput.rows Q ↔ Concise.ContactInput.rows R := by
  apply rw_literal.trans
  apply Iff.trans _ rw_literal.symm
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨_,de⟩ := d.left e
    exact ⟨_,rw_transfer d de h⟩
  rintro ⟨e,h⟩
  obtain ⟨_,de⟩ := d.right e
  exact ⟨_,rw_transfer d.flip de h⟩

theorem rw_comparison : Concise.ContactInput.phase Q ↔ ∃ e, rw_at Q e ∧ DistinctAxis Q e :=
  op_solution.trans (exists_congr fun _ => rw_pointed)

#print axioms rw_line
#print axioms rw_column
#print axioms rw_same
#print axioms rw_pair_literal
#print axioms rw_hit
#print axioms rw_literal
#print axioms rw_natural
#print axioms rw_comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
