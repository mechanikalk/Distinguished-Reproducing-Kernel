import RHRepeatUnordered
import ThermalFactorCount

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- With the count forced, the same two readings determine the two
    individual rows, without choosing an order. -/
theorem thermal_factor_recover (w : rw_marked Q e o f M D P)
    {allow : X → Prop} (two : IntrinsicSum Q e e r)
    (xy : IntrinsicSum Q x y E) (prod : am_mul Q e o x y N)
    (first : ShiftFit Q e o e E N A) (second : ShiftFit Q e o r E N B)
    (pair : FactorPair Q e o r allow A B) :
    (∃ a, allow a ∧ SameRow Q a x) ∧ (∃ b, allow b ∧ SameRow Q b y) := by
  obtain ⟨a,b,F,G,aa,ab,_,_,sf,pg,af,bf⟩ := pair
  obtain ⟨fe,gn⟩ := (thermal_fit_unique w two first second F G).mp ⟨af,bf⟩
  have sum := (ag_rows w am_refl am_refl fe).mp sf
  have mul := am_move w pg am_refl am_refl gn
  rcases repeat_split w sum xy mul prod with ax | ay
  · have by' := (an_group w).cancel ((ag_rows w ax am_refl am_refl).mp sum) xy am_refl
    exact ⟨⟨a,aa,ax⟩,b,ab,by'⟩
  have bx := (an_group w).cancel ((ag_rows w ay am_refl am_refl).mp sum) (an_swap w xy) am_refl
  exact ⟨⟨b,ab,bx⟩,a,aa,ay⟩

theorem thermal_factor_same (w : rw_marked Q e o f M D P)
    (left : ShiftFit Q e o v E N A) (right : ShiftFit Q e o v E N B) :
    SameRow Q A B := by
  obtain ⟨p,q,t,vn,ep,vq,et⟩ := left
  obtain ⟨a,b,c,va,ea,vb,ec⟩ := right
  have pa := am_congr w vn va am_refl am_refl
  have qb := (an_group w).single ((ag_rows w am_refl pa am_refl).mp ep) ea
  have tc := am_congr w vq vb am_refl qb
  exact (an_group w).single ((ag_rows w am_refl tc am_refl).mp et) ec

/-- Lift an arbitrary representative of the same row to a measured
    factor, keeping both output names. -/
theorem thermal_factor_lift (w : rw_marked Q e o f M D P)
    (hx : ∃ z, hs_pair Q e o true e z e z x) (ax : SameRow Q a x) :
    ∃ u v t, ShellFactor Q e o a u v ∧ IntrinsicSum Q e x u ∧
      IntrinsicSum Q x x t ∧ IntrinsicSum Q e t v ∧ Aligned Q e u ∧ Aligned Q e v := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,ex⟩ := add e x
  obtain ⟨v,ux⟩ := add u x
  obtain ⟨t,xx,et,ru,rv⟩ := thermal_factor_expand w (u:=u) (v:=v) (x:=x) ⟨hx,ex,ux⟩
  obtain ⟨p,ep,np⟩ := (shell_compact_range w).mp hx
  have ha := (shell_compact_range w).mpr ⟨p,(ag_rows w am_refl am_refl ax).mpr ep,np⟩
  exact ⟨u,v,t,⟨ha,(ag_rows w am_refl ax am_refl).mpr ex,
    (ag_rows w am_refl ax am_refl).mpr ux⟩,ex,xx,et,ru,rv⟩

#print axioms thermal_factor_recover
#print axioms thermal_factor_same
#print axioms thermal_factor_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
