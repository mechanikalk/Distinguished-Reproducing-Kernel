import BOpFar
import BOpLocal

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

/-- The very same spacing is live, retains every later test, and
    bounds all entries with coprime cofactor. -/
def BOpSlice (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (i : X) : Prop :=
  ∀ m t r, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o t → ¬ SameRow Q t o →
    rc_count Q e o r → ∃ d a, BSlActive Q e o F G i d a ∧
      Smaller Q e o r d ∧ BSpAvoid Q e o t d ∧
      (∀ q j x y, rc_count Q e o q → ¬ SameRow Q q o → BSpAvoid Q e o d q →
        am_mul Q e o d q j → G j x → am_mul Q e o m x y → Box Q e o y j) ∧
      ∀ l, IntrinsicSum Q i e l → BOFades Q e o F l →
        BMoFar Q e o (BSlSlice Q e o d d G) ∧
        (BMoSide Q e o (BSlSlice Q e o d d G) → BOFades Q e o F i)

theorem bop_slice (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ni : ¬ SameRow Q i o) (more : BUAdvance Q e o A B s) :
    BOpSlice Q e o (BUCoeff Q e o A B h) G i := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB hh path
  obtain ⟨b,hb,nb,rule⟩ := bop_local w hA hB mask nh path ni more
  obtain ⟨k,hk,nk,linear⟩ := (bgr_marked w hA hB mask nh more path).1
  intro m t r hm nm ht nt hr
  obtain ⟨s,hs,bt⟩ := cd_mul w hb ht
  obtain ⟨l,hl,mk⟩ := cd_mul w hm hk
  obtain ⟨d,a,hd,nd,da,na,clean,rd,small⟩ :=
    bop_choose w data one fac hs (aq_live w bt nb nt)
      (fun p hp miss => rule p hp (fun pb => miss (cd_trans w pb ⟨t,ht,bt⟩)))
      hl (aq_live w mk nm nk) hr
  have active := bsl_active w hA hB mask path hd nd da na
  refine ⟨d,a,active,rd,?_,?_,(bmo_slice w active hd nd (cd_self w hd)).2⟩
  · exact fun p hp pd pt =>
      clean p hp pd (cd_trans w pt ⟨b,hb,aq_comm w bt (cd_axis w ht)⟩)
  intro q j x y hq nq skip dq jx mx
  obtain ⟨c,qc⟩ := data.1 q hq nq
  have ac := bsl_product w data one fac hd nd hq nq skip dq da qc jx
  exact bop_spread w hm hk hd hq (data.2.1 d a hd nd da) mk dq ac mx small
    (fun _ kq => linear q c _ hq nq qc kq)

#print axioms BOpSlice
#print axioms bop_slice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
