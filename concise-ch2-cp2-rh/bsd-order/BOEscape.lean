import BOArithmetic

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {A B E F J R S T U V W Y Z : X}

/-- A live position on either cubic cannot be obtained from the
    opposite chord, even after allowing its exchange partner. -/
def BOEscape (Q : X → X → Prop) (e o n j k d c u A J : X) : Prop :=
  (∃ x U r, BJPoint Q e o c x U ∧ IntrinsicSum Q x d r ∧ ¬ SameRow Q r o ∧
    ¬ BWCover Q e o d c j k A J x U) ∨
  ∃ V B Z Y v T U, BWChord Q e o A J V B Z Y v T U ∧
    ¬ (BZPair Q e o n c u V B ∨ BZPair Q e o n c u Z Y)

theorem bo_escape (laws : BOArithmetic Q e o n q a d c A J)
    (arith : BWArithmetic Q e o n q a j k d c u A J E F)
    (triple : BWTriple Q e o q d c W j k A J) :
    BOIndependent Q e o q a d c A J e ↔ BOEscape Q e o n j k d c u A J := by
  refine laws.2.2.2.1.trans ?_
  constructor
  · rintro (⟨r,⟨nr,x,U,pt,xr⟩,miss⟩|⟨V,⟨nv,B,pt⟩,miss⟩)
    · exact .inl ⟨x,U,r,pt,xr,nr,fun ok => miss ((triple.1 x U r pt xr nr).mp ok)⟩
    obtain ⟨⟨Z,Y,v,T,U,pair⟩,all⟩ := arith.2.1 V B pt nv
    exact .inr ⟨V,B,Z,Y,v,T,U,pair,fun ok => miss ((all Z Y v T U pair).2.2.mpr ok)⟩
  rintro (⟨x,U,r,pt,xr,nr,miss⟩|⟨V,B,Z,Y,v,T,U,pair,miss⟩)
  · exact .inl ⟨r,⟨nr,x,U,pt,xr⟩,fun ok => miss ((triple.1 x U r pt xr nr).mpr ok)⟩
  have all := (arith.2.1 V B pair.1 pair.2.2.1).2 Z Y v T U pair
  exact .inr ⟨V,⟨pair.2.2.1,B,pair.1⟩,fun ok => miss (all.2.2.mp ok)⟩

/-- A new direction on each side suffices for two, even if the
    same rational number represents both of them. -/
theorem bo_both (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e n)
    (left : BOLeft Q e o d c r) (ml : ¬ BNBase Q e o q r)
    (right : BORight Q e o A J s) (mr : ¬ BNBase Q e o a s) :
    BOIndependent Q e o q a d c A J n := by
  have start : BOChain Q e o q a d c A J o (BNBase Q e o q) (BNBase Q e o a) :=
    bo_chain_start am_refl
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact ⟨_,_,bo_right (bo_left start step left ml) two right mr⟩

#print axioms BOEscape
#print axioms bo_escape
#print axioms bo_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
