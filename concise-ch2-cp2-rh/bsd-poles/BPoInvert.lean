import BPoMultiple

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

theorem bpo_rational (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (cx : BPoClear Q e o n x) : ZRational Q e o x := by
  obtain ⟨d,a,hd,nd,dx,ha⟩ := cx
  exact bp_div w (zr_whole w hd) (zr_whole w ha)
    (fun dd => nd (bhc_signed (cd_zero w prime.1 dd))) dx

theorem bpo_no_unit (w : rw_marked Q e o f M D P)
    (hit : BPoMultiple Q e o n n e) : False := by
  obtain ⟨a,⟨d,b,_,nd,da,hb⟩,na⟩ := hit
  exact nd ⟨b,hb,packet_commute w da na (am_one_right w (ad_axis w da))⟩

theorem bpo_convert (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (hd : Whole Q e o d) (od : ¬ BPEven Q e o n d)
    (dx : am_mul Q e o d x a) (ra : BPEven Q e o r a) :
    BPoMultiple Q e o n r x := by
  obtain ⟨b,hb,rb⟩ := ra
  have nd : ¬ SameRow Q d o := fun dd => od (bhc_signed (cd_zero w prime.1 dd))
  obtain ⟨u,ud⟩ := ap_divide w (ad_axis w dx) (am_star_axis w (whole_real w hb)) nd
  have du := aq_comm w ud (ad_axis w dx)
  obtain ⟨v,ru,_⟩ := am_total w (ad_axis w rb) u
  exact ⟨u,⟨d,b,hd,od,du,hb⟩,am_move w ru am_refl am_refl
    ((am_cancel w nd (packet_commute w ru du rb) dx).mpr am_refl)⟩

/-- If some signed count clears kx to an odd row, 1/(kx) can itself
    be cleared by that odd row. -/
theorem bpo_invert (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (hk : Whole Q e o k) (rx : ZRational Q e o x)
    (test : BPoAt Q e o n k x) :
    ∃ u U, BPoClear Q e o n u ∧ am_mul Q e o k u U ∧ am_mul Q e o U x e := by
  obtain ⟨t,b,a,kt,hb,bt,ha,oa⟩ := test
  have rt := zr_mul w (zr_whole w hk) rx kt
  have nt : ¬ SameRow Q t o := fun to' => oa
    (bhc_signed (cd_zero w prime.1 ((am_zero w bt).mpr (.inr to'))))
  obtain ⟨u,ut⟩ := ap_divide w (zr_axis w rt) (cd_axis w (count_one w)) nt
  have au := aq_comm w (packet_commute w bt ut (am_one_right w (ad_axis w bt)))
    (am_star_axis w (whole_real w ha))
  obtain ⟨U,uk,_⟩ := am_total w (ad_axis w ut) k
  exact ⟨u,U,⟨a,b,ha,oa,au,hb⟩,aq_comm w uk (ad_axis w kt),am_compose w uk kt ut⟩

#print axioms bpo_rational
#print axioms bpo_no_unit
#print axioms bpo_convert
#print axioms bpo_invert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
