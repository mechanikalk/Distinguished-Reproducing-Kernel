import BOpPick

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

/-- A single magnification absorbs five copies of the square
    of any endpoint at most twice as far as the index. -/
theorem bop_price (w : rw_marked Q e o f M D P) :
    ∃ p, rc_count Q e o p ∧ ¬ SameRow Q p o ∧
      ∀ n i r s t, rc_count Q e o n → rc_count Q e o i →
        (∃ a, IntrinsicSum Q n n a ∧ Within Q e o i a) →
        am_mul Q e o i i r → am_mul Q e o n n s → am_mul Q e o p s t →
        ∃ b c d, IntrinsicSum Q r r b ∧ IntrinsicSum Q b b c ∧
          IntrinsicSum Q c r d ∧ Within Q e o d t := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,two⟩ := plus e e
  obtain ⟨v,four⟩ := plus u u
  obtain ⟨g,five⟩ := plus v e
  have hu := rc_succ (count_one w) two
  have nu := roc_live w (count_one w) two
  have hv := count_add w hu hu four
  obtain ⟨h,hh,uu⟩ := cd_mul w hu hu
  obtain ⟨p,hp,gh⟩ := cd_mul w (rc_succ hv five) hh
  refine ⟨p,hp,aq_live w gh (roc_live w hv five) (aq_live w uu nu nu),?_⟩
  rintro n i r s t hn hi ⟨a,nn,ia⟩ ir ns ps
  have un := (ri_double w two).mpr nn
  obtain ⟨x,_,ax⟩ := cd_mul w (count_add w hn hn nn) (count_add w hn hn nn)
  have hs := count_mul w hn hn ns
  have hx := count_add w hn hn nn
  obtain ⟨y,_,hy⟩ := cd_mul w hh hs
  have xy := am_congr w ax (bop_grid w uu ns un un hy) am_refl am_refl
  have ry := within_trans w (be_both w hi hx ia ir ax)
    (show Within Q e o x y from ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xy⟩)
  have gy := bhc_assoc w gh hy ps
  have ar := cd_axis w (count_mul w hi hi ir)
  obtain ⟨b,br⟩ := plus r r
  obtain ⟨c,bc⟩ := plus b b
  obtain ⟨d,cr⟩ := plus c r
  obtain ⟨j,rj,_⟩ := am_total w ar g
  have rb := aq_comm w ((ri_double w two).mpr br) ar
  have rd := (an_group w).single
    (ag_distrib w five (bcr_twice w rb four bc) (am_one_right w ar) rj) cr
  have gr := aq_comm w (am_move w rj am_refl am_refl rd) (cd_axis w (rc_succ hv five))
  exact ⟨b,c,d,br,bc,cr,be_mono w (rc_succ hv five) ry gr gy⟩

#print axioms bop_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
