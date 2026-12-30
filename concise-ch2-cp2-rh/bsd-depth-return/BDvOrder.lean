import BDvLayers
import BUReading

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

/-- At two the total is exactly two plus the depth. This direction
    needs no estimate and no free point. -/
theorem bdv_two (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (left : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (right : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (ij : Smaller Q e o i j) :
    ∃ p x y, IntrinsicSum Q e e p ∧ BOTotal Q e o G p x ∧
      BOTotal Q e o H p y ∧ Smaller Q e o x y := by
  obtain ⟨_,⟨p,two,prime,ph⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have blank : BUCoeff Q e o A B h p o := bu_at w prime (.inl ⟨ph,am_refl⟩) (am_null w)
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  obtain ⟨x,pi'⟩ := (an_group w).reversible.toProbeSum.total p i
  obtain ⟨y,pj⟩ := (an_group w).reversible.toProbeSum.total p j
  obtain ⟨d,hd,nd,id'⟩ := ij
  exact ⟨p,x,y,two,bo_second w two one blank left pi',bo_second w two one blank right pj,
    d,hd,nd,defect_assoc w pi' id' pj⟩

/-- Below one successful depth, ordering all double totals already
    forces agreement of depth. Neither lower layer is assumed thin. -/
theorem bdv_order (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (left : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (right : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (jk : Smaller Q e o j k) (fade : BOFades Q e o (BUCoeff Q e o A B h) k) :
    SameRow Q i j ↔ ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
      BOTotal Q e o G n x → BOTotal Q e o H n y → Within Q e o x y := by
  have law := bu_reading w hA hB mask
  constructor
  · intro eq n x y hn nn nx ny
    have same := ((law.2.2.2 i G left).2.2.2 j H right).mpr eq
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (same n x y hn nn nx ny)⟩
  intro le
  have hi := (bo_layer w law.1 left).1
  have hj := (bo_layer w law.1 right).1
  obtain ⟨d,hd,id'|jd⟩ := rc_distance w hi hj
  · rcases hs_row_cases w d o with eq|nd
    · exact (rc_add_zero w eq).mp id'
    obtain ⟨n,x,y,hn,nn,nx,ny,lt⟩ :=
      bdv_reverse w law.1 (bu_start am_refl am_refl) left right ⟨d,hd,nd,id'⟩ jk fade
    exact (read_no_back w lt (le n x y hn nn nx ny)).elim
  rcases hs_row_cases w d o with eq|nd
  · exact am_rev ((rc_add_zero w eq).mp jd)
  obtain ⟨p,y,x,two,ny,nx,lt⟩ := bdv_two w hA hB mask right left ⟨d,hd,nd,jd⟩
  exact (read_no_back w lt (le p x y (rc_succ (count_one w) two) (ri_two_live w two) nx ny)).elim

#print axioms bdv_two
#print axioms bdv_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
