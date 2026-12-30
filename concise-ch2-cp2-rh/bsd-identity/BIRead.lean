import BIGram
import BISigns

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

/-- Agreement in both tables before and after doubling is exactly
    a nonblank mixed pairing of the two retained states. -/
theorem bi_read (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b)
    (xr : IntrinsicSum Q x x r) (us : IntrinsicSum Q u u s)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h a)
    (rg : Aligned Q e g) (ig : am_mul Q e o i g b)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (ev' : HMEigen Q e o F R (HMCore Q e o F R N) g Y Z)
    (pair : HTPair Q e o F U Y t) :
    (SameCell K L x y u v ∧ SameCell K L r y s v) ↔ ¬ SameRow Q t o :=
  ((bi_same w hi rh ih rg ig).trans (sight_two w kc lc xy uv xr us)).symm.trans
    (bi_gram w idx seed ev ev' pair)

/-- The two hidden readings already agree at the original scale.
    Their doubles separate exactly when the states pair to a blank. -/
theorem bi_hidden_read (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b)
    (xr : IntrinsicSum Q x x r) (us : IntrinsicSum Q u u s)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h a)
    (rg : Aligned Q e g) (ig : am_mul Q e o i g b)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (ev' : HMEigen Q e o F R (HMCore Q e o F R N) g Y Z)
    (pair : HTPair Q e o F U Y t)
    (hidden : BSDHidden Q K L x y) (hidden' : BSDHidden Q K L u v) :
    SameCell K L x y u v ∧ (SameCell K L r y s v ↔ ¬ SameRow Q t o) ∧
      (¬ SameCell K L r y s v ↔ SameRow Q t o) := by
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := bsd_one_cell w kc lc
  have left := (all x y).mp hidden
  have right := (all u v).mp hidden'
  have same : SameCell K L x y u v :=
    ⟨fun k => (left.1 k).trans (right.1 k).symm,fun l => (left.2 l).trans (right.2 l).symm⟩
  have read := bi_read w kc lc hi idx seed xy uv xr us rh ih rg ig ev ev' pair
  have doubled : SameCell K L r y s v ↔ ¬ SameRow Q t o :=
    ⟨fun eq => read.mp ⟨same,eq⟩,fun live => (read.mpr live).2⟩
  exact ⟨same,doubled,fun diff => (ro_cases w t).resolve_right (fun live =>
    diff (doubled.mpr live)),fun zero eq => doubled.mp eq zero⟩

#print axioms bi_read
#print axioms bi_hidden_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
