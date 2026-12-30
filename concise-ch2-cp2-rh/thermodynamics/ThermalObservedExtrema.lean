import ThermalFeedbackStages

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

/-- Compare two measurements of an attained maximum without identifying
    the predicates for their collections by function equality. -/
theorem thermal_peak_agreement (w : rw_marked Q e o f M D P)
    {E' H' : X → Prop} (agree : ∀ z, E' z ↔ H' z)
    (top : RadiusPeak Q e o E' x m) (high : RadiusPeak Q e o H' y n) :
    SameRow Q m n := by
  have nm := top.2.2 y n ((agree y).mpr high.1) high.2.1
  obtain ⟨g,ng,mg⟩ := high.2.2 x m ((agree x).mp top.1) top.2.1
  exact (rc_add_zero w (thermal_gap_vanishes w mg ng nm am_refl)).mp mg

/-- Any peak and any nearest contact work. Recover the positive axis
    and the inverse relation before comparing two different stages. -/
theorem thermal_observed_extrema (w : rw_marked Q e o f M D P)
    (ee : Q e e) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {E' : X → Prop} (run : RetentionAfter Q e o K L (SameRow Q o) i E')
    (top : RadiusPeak Q e o E' x m) (near : NearestContact Q e o E' z p) :
    rc_count Q e o m ∧ ¬ SameRow Q m o ∧ ro_positive Q e o x ∧
    am_mul Q e o x x m ∧ am_mul Q e o x z e ∧ am_mul Q e o m p e := by
  rcases thermal_retention_cases run with base|⟨j,W',prev,add,next⟩
  · obtain ⟨y,hy,yz⟩ := near.1
    exact False.elim ((am_is_zero w).mpr (am_rev ((base.2 y).mpr hy)) z yz)
  have ni := (ro_rise w (roc_nonnegative w (thermal_retention_count prev)) (ro_unit w) add).2
  obtain ⟨cm,nm,_⟩ := thermal_retained_count w k' l' ni run top
  have initial : RadiusPeak Q e o (SameRow Q o) o o := by
    refine ⟨am_refl,ap_zero w o,?_⟩
    intro y t oy yy
    exact thermal_le_same w (ap_unique w yy (ap_compat w (ap_zero w o) oy oy am_refl))
  obtain ⟨_,b,_,_,old,_⟩ := thermal_retention_growth w k' l' initial prev
  obtain ⟨d,n,_,_,bd,_,_,_,_,dd,_,_,high,_,only,_⟩ := thermal_retained_peak w k' l' old
  have mn := thermal_peak_agreement w next high top
  have xd := (only x m ((next x).mpr top.1) top.2.1).mp (am_rev mn)
  obtain ⟨d',bd',pd'⟩ := (compact_entries w k').2.2 b
  have px := ro_pos_transfer w pd' (am_trans
    ((compact_entries w k').2.1 b b d' d bd' bd) (am_rev xd))
  have xx := am_move w dd (am_rev xd) (am_rev xd) mn
  obtain ⟨y',_,u',q',bd'',peak',_,_,_,_,yu,_,tq,_,_,_,_,unique',_⟩ :=
    thermal_contact_step w ee k' l' old next
  have yx := am_trans ((compact_entries w k').2.1 b b y' d bd'' bd) (am_rev xd)
  obtain ⟨zu,pq⟩ := unique' z p near
  have tm := thermal_peak_agreement w (fun _ => Iff.rfl) peak' top
  exact ⟨cm,nm,px,xx,am_move w yu yx (am_rev zu) am_refl,am_move w tq tm (am_rev pq) am_refl⟩

#print axioms thermal_peak_agreement
#print axioms thermal_observed_extrema
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
