import HYDisjoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C E Y Z : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- The index enumeration counts values by units. It need not make
    equality of all names decidable. On this subset, equal rows agree. -/
def HYList (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (G : (X → X → Prop) → X → Prop) (k : X) : Prop :=
  IndexSum Q o S G ∧ (∀ g h, S g → S h → SameRow Q g h → g = h) ∧
    G (fun _ x => x = e) k

theorem hy_list (w : rw_marked Q e o f M D P) (sum : IndexSum Q o S G)
    (sep : ∀ g h, S g → S h → SameRow Q g h → g = h) :
    ∃ k, HYList Q e o S G k ∧ ∀ b, HYList Q e o S G b → SameRow Q b k := by
  obtain ⟨k,units⟩ := index_total (u':=fun _ x => x = e) w sum (fun _ _ => ⟨e,rfl⟩)
  refine ⟨k,⟨sum,sep,units⟩,fun _ alt => index_single (u':=fun _ x => x = e) w sum ?_ alt.2.2 units⟩
  rintro _ _ _ _ rfl rfl
  exact am_refl

/-- At every insertion add the actual measured mass. The common
    multiplier enters only in the final scalar comparison of the step. -/
theorem hy_count (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (choose : HYChoose I X) (seed : HOSpace Q e o F R N) (rd : Aligned Q e d)
    (list : HYList Q e o S G k)
    (entries : ∀ h, S h → ∃ U V s r, HWShare Q e o I F R N U V h s ∧
      IntrinsicSum Q r r s ∧ am_mul Q e o d r e) :
    rc_count Q e o k ∧ ∃ W m, HYSum Q e o F R N G W ∧ HTPair Q e o F W W m ∧
      HTPair Q e o F W N m ∧ am_mul Q e o d m k := by
  refine (list.1 (fun S G => IndexSum Q o S G ∧
    ∀ k, (∀ g h, S g → S h → SameRow Q g h → g = h) → G (fun _ x => x = e) k →
    (∀ h, S h → ∃ U V s r, HWShare Q e o I F R N U V h s ∧
      IntrinsicSum Q r r s ∧ am_mul Q e o d r e) →
    rc_count Q e o k ∧ ∃ W m, HYSum Q e o F R N G W ∧ HTPair Q e o F W W m ∧
      HTPair Q e o F W N m ∧ am_mul Q e o d m k)
    ?_ ?_).2 k list.2.1 list.2.2 entries
  · refine ⟨index_empty,?_⟩
    rintro _ _ rfl _
    obtain ⟨W,empty,ww,wn⟩ := hy_empty w idx seed
    exact ⟨rc_null am_refl,W,_,empty,ww,wn,am_zero_right w rd⟩
  rintro S G h ⟨old,ih⟩ fresh
  refine ⟨index_next old fresh,?_⟩
  rintro k sep ⟨b,_,units,rfl,be⟩ all
  obtain ⟨cb,W,m,prev,ww,wn,dm⟩ := ih b
    (fun _ _ i j => sep _ _ (.inl i) (.inl j)) units (fun _ i => all _ (.inl i))
  obtain ⟨U,V,s,r,share,rr,dr⟩ := all h (.inr rfl)
  obtain ⟨ev,t,B,_,tt,part,bb,bn,_⟩ := share
  have no : ∀ g, S g → ¬ SameRow Q g h := by
    intro g sg gh
    have eq := sep g h (.inl sg) (.inr rfl) gh
    cases eq
    exact fresh sg
  have off := hy_away w idx old prev no ev part
  obtain ⟨_,scale⟩ := part.2.1
  have core := hy_keep w idx ev.1.1 part.1 scale
  obtain ⟨Y,cy,plus⟩ := hy_add w idx choose prev.1 core
  obtain ⟨u,mt⟩ := (an_group w).reversible.toProbeSum.total m t
  have both := hy_diagonal w idx (ho_valid prev.1.1) part.1 (ho_valid cy.1)
    (ho_valid seed) plus off ww wn bb bn mt
  obtain ⟨_,du,_⟩ := am_total w rd u
  have dt := am_move w dr am_refl (ri_half_unique w rr tt am_refl) am_refl
  exact ⟨rc_succ cb be,Y,u,hy_insert w idx seed prev ev part cy plus,both.1,both.2,
    am_move w du am_refl am_refl ((an_group w).single (ag_distrib w mt dm dt du) be)⟩

#print axioms HYList
#print axioms hy_list
#print axioms hy_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
