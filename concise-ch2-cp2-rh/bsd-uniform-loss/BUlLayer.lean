import BUlPack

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Use the length of the nonvanishing test at this very layer. -/
def BUlWidth (Q : X → X → Prop) (e o i q : X) : Prop :=
  (SameRow Q i o ∧ IntrinsicSum Q e e q) ∨
  (¬ SameRow Q i o ∧ ∃ r, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e q)

theorem bul_width (w : rw_marked Q e o f M D P) (i : X) :
    ∃ q, BUlWidth Q e o i q := by
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  rcases hs_row_cases w i o with io|ni
  · exact ⟨r,.inl ⟨io,two⟩⟩
  obtain ⟨q,three⟩ := (an_group w).reversible.toProbeSum.total r e
  exact ⟨q,.inr ⟨ni,r,two,three⟩⟩

theorem bul_layer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (width : BUlWidth Q e o i q) :
    rc_count Q e o q ∧ ¬ SameRow Q q o ∧ BUlSlots Q e o h q G := by
  rcases width with ⟨io,two⟩|⟨ni,r,two,three⟩
  · have src := (bu_reading w hA hB mask).1
    have same := (bo_layers w src src (bo_begin am_refl) path (am_rev io)).mpr
      (fun n _ _ hn nn => src.2.2 n n _ _ hn nn am_refl)
    refine ⟨rc_succ (count_one w) two,ri_two_live w two,?_⟩
    intro p j n hp keep nj pn
    obtain ⟨k,m,x,pk,root,mx,nx⟩ := bul_two w hA hB mask two p j n hp keep nj pn
    have hm := root.2.2.1
    have nm := root.2.2.2.1
    obtain ⟨y,my⟩ := (bo_layer w src path).2.1 m hm nm
    exact ⟨k,m,y,pk,root,my,fun yo => nx (am_trans (same m x y hm nm mx my) yo)⟩
  have hr := rc_succ (count_one w) two
  exact ⟨rc_succ hr three,roc_live w hr three,bul_three w hA hB mask path ni two three⟩

#print axioms BUlWidth
#print axioms bul_width
#print axioms bul_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
