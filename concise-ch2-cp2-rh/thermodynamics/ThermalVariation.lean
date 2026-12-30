import ThermalNormalOrder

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

/-- Compare arbitrary positive ratios and include the origin
    as the second geometry. At equal ratios the cross products
    become squares. The statement does not need a limit. -/
theorem thermal_variation (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (first : ModeGeometry Q e o K L r s T x W p q A G N)
    (next : ModeGeometry Q e o K L r s S y z i j B H R)
    (pt : ro_positive Q e o T) (ps : ro_real_square Q e o S)
    (pp : ro_positive Q e o p) (pq : ro_positive Q e o q) :
    ∃ c d F l m C u J U V, am_mul Q e o c T S ∧ IntrinsicSum Q c d e ∧
      am_mul Q e o F R N ∧ ShiftFit Q e o d A G F ∧
      (∀ h, am_mul Q e o h R N ↔ SameRow Q h F) ∧
      am_mul Q e o p y l ∧ am_mul Q e o q z m ∧
      IntrinsicSum Q l m C ∧ am_mul Q e o d C u ∧ IntrinsicSum Q B u A ∧
      IntrinsicSum Q C B J ∧ ro_positive Q e o J ∧
      (∃ h k t, am_mul Q e o x y h ∧ am_mul Q e o W z k ∧
        IntrinsicSum Q h k t ∧ IntrinsicSum Q r J t) ∧
      am_mul Q e o T A U ∧ am_mul Q e o S B V ∧
      (∃ h g, IntrinsicSum Q S h T ∧ am_mul Q e o h J g ∧ IntrinsicSum Q V g U) ∧
      (ro_less Q e o S T → ro_positive Q e o d ∧ ro_less Q e o B A ∧ ro_less Q e o R N) ∧
      (¬ SameRow Q S o → ¬ SameRow Q S T →
        ∀ a b, ShiftFit Q e o e a b N ∧ ShiftFit Q e o d a b F ↔
          SameRow Q a A ∧ SameRow Q b G) := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ns := (ro_rise w pr.1 (ro_unit w) three).2
  have rt := am_star_axis w (ro_self w pt.1)
  have rs := am_star_axis w (ro_self w ps)
  obtain ⟨c,ct⟩ := ap_divide w rt rs pt.2
  obtain ⟨d,cd⟩ := (an_group w).reversible.onto c e
  obtain ⟨F,l,m,C,u,fr,only,fit,py,qz,lm,dc,bu⟩ := thermal_normal_shift w ns first next ct cd
  obtain ⟨ep,eq,add,mul,prod,_,pw,_⟩ := thermal_geometry_read w first
  obtain ⟨ei,ej,ij,_,_,py',pz,pr',_⟩ := thermal_geometry_read w next
  obtain ⟨J,cb⟩ := (an_group w).reversible.toProbeSum.total C B
  obtain ⟨U,ta,_⟩ := am_total w rt A
  obtain ⟨V,sb,_⟩ := am_total w rs B
  have pc := ro_rise w (ro_times w pp py' py).1 (ro_times w pq pz qz) lm
  have cap := thermal_capacity_link w (ad_axis w prod) (am_star_axis w (ro_self w pw.1))
    two ep eq ei ej ij py qz lm cb
  have change := thermal_scaled_change w ct cd dc bu ta sb cb
  have order := thermal_normal_order w pt pr' (ro_rise w pp.1 pq add) (ro_times w pp pq mul)
    pc ct cd fr fit dc bu
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,yi,_,_,zj,_⟩ := next
  have pj := ro_rise w (ro_add w (ro_diag w yi) (ro_diag w zj) ij) pc (an_swap w cb)
  refine ⟨c,d,F,l,m,C,u,J,U,V,ct,cd,fr,fit,only,py,qz,lm,dc,bu,cb,pj,cap,ta,sb,change,order,?_⟩
  intro so st
  have nc : ¬ SameRow Q c o := fun co => so ((am_zero w ct).mpr (.inl co))
  have nd : ¬ SameRow Q d o := fun zero => st (am_congr w ct am_one_left
    ((rc_add_zero w zero).mp cd) am_refl)
  exact thermal_normal_unique w nc nd cd (thermal_normal_endpoint w k' l' two three first) fit

#print axioms thermal_variation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
