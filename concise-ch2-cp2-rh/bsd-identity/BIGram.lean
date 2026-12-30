import BSDReturn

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


variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {N : (X × (α → X)) × (X × (α → X))} {h : X}
variable {U V Y Z : (X × (α → X)) × (X × (α → X))} {g : X}

/-- When the two values agree as rows, the same nonblank factor
    relates both readings at every retained test. -/
theorem bi_line (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (ev' : HMEigen Q e o F R (HMCore Q e o F R N) g Y Z)
    (same : SameRow Q h g) :
    ∃ s, ¬ SameRow Q s o ∧ ∀ B, HMCore Q e o F R N B → ∀ a b,
      HTPair Q e o F U B a → HTPair Q e o F Y B b → am_mul Q e o s a b := by
  have two : HMEigen Q e o F R (HMCore Q e o F R N) h Y Z :=
    ⟨ev'.1,ev'.2.1,fun B keep a b ya zb =>
      am_move w (ev'.2.2 B keep a b ya zb) (am_rev same) am_refl am_refl⟩
  obtain ⟨_,_,s,_,_,un,yn,_,_,live,mul,_⟩ := hm_simple w idx seed ev two
  have read := hm_propagate w idx (hm_full w idx ev) (hm_full w idx two) un yn mul
  exact ⟨s,live,fun B keep => keep.2 s U Y ev.1.1.1 two.1.1.1 read⟩

/-- The mixed pairing detects precisely when the two values agree.
    Test proportionality against the second state itself. -/
theorem bi_gram (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (ev' : HMEigen Q e o F R (HMCore Q e o F R N) g Y Z)
    (pair : HTPair Q e o F U Y t) :
    SameRow Q h g ↔ ¬ SameRow Q t o := by
  constructor
  · intro same zero
    obtain ⟨_,_,read⟩ := bi_line w idx seed ev ev' same
    obtain ⟨m,yy,live⟩ := ev'.2.1
    exact live ((am_zero w (read Y ev'.1.1 t m pair yy)).mpr (.inr zero))
  intro live
  have one := (hk_full w idx (hm_full w idx ev)).1
  have two := (hk_full w idx (hm_full w idx ev')).1
  exact (hs_row_cases w h g).resolve_right (fun diff => live (ht_orthogonal w idx one two diff pair))

/-- At distinct values the mixed pairing exists and has the blank row. -/
theorem bi_orthogonal (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (ev' : HMEigen Q e o F R (HMCore Q e o F R N) g Y Z)
    (diff : ¬ SameRow Q h g) :
    ∃ t, HTPair Q e o F U Y t ∧ SameRow Q t o := by
  obtain ⟨t,pair⟩ := ht_pair_total w idx (ho_valid ev.1.1.1) (ho_valid ev'.1.1.1)
  exact ⟨t,pair,(ro_cases w t).resolve_right (fun live =>
    diff ((bi_gram w idx seed ev ev' pair).mpr live))⟩

#print axioms bi_line
#print axioms bi_gram
#print axioms bi_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
