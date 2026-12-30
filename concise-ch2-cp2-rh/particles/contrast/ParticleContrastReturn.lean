import ParticleContrastAnchor
import ParticleContrastJoin
import ParticleContrastMode

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The critical and second shells are realized. The thermal comparison
    selects exactly one graph and identifies the previously measured
    changing action on the same four families. -/
theorem particle_contrast_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t k U,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧ am_mul Q e o r t U ∧
      TransferTest Q e o K r t t r e ∧ ReportRates Q e o K r t U t U k k t ∧
      (∃ i, Turn Q e o i) ∧
      (∀ j, SectionOrder Q e o K j ↔
        SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t) ∧
      (∀ x y q s p t, hs_read Q e o true e x e o q s →
        hs_read Q e o true e y e o p t →
        ∃ z l u, hs_read Q e o true e z e o l u ∧ am_mul Q e o s t u ∧
          ∀ b, am_mul Q e o s p b → IntrinsicSum Q q b l) ∧
      ∃ H W 𝓣,
      (∃ x q, ap_value Q e o x x e ∧ hs_read Q e o true e x e o q H ∧ Critical Q e o H) ∧
      (∃ x q s, ap_value Q e o x x r ∧ hs_read Q e o true e x e o q s) ∧
      IntrinsicSum Q H H e ∧ IntrinsicSum Q H W o ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧
      ProjectionTrace Q e o K r t 𝓣 o ∧ (∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K e H o W F' G') ∧
      (∀ 𝓤, SharedOperator Q e o K L 𝓤 →
        (∀ x, ∃ z, OperatorRead Q e o K 𝓤 x z) ∧
        (JoinRule Q e o K 𝓤 ↔ OrderAgreement Q e o K 𝓤) ∧
        (OrderAgreement Q e o K 𝓤 ↔ ProductRule Q e o K L 𝓤) ∧
        ((OrderAgreement Q e o K 𝓤 ∧ ProjectionTrace Q e o K r t 𝓤 o) ↔
          (∀ F' G', 𝓤 F' G' ↔ 𝓣 F' G')) ∧
        ((OrderAgreement Q e o K 𝓤 ∧ ProjectionTrace Q e o K r t 𝓤 o) ↔
          OperatorMode Q e o K L U t k t 𝓤) ∧
        ∀ x j q s z, OrderAgreement Q e o K 𝓤 →
          ap_value Q e o x x j → hs_read Q e o true e x e o q s →
          OperatorRead Q e o K 𝓤 x z →
          (SameRow Q j r → (ProjectionTrace Q e o K r t 𝓤 o ↔ SameRow Q z o)) ∧
          (Critical Q e o s → (ProjectionTrace Q e o K r t 𝓤 o ↔ am_mul Q e o s s z))) ∧
      (∀ x j q s z, ap_value Q e o x x j → hs_read Q e o true e x e o q s →
        OperatorRead Q e o K 𝓣 x z →
        (∃ v, am_mul Q e o H q v ∧ IntrinsicSum Q z v s) ∧
        (SameRow Q z o ↔ SameRow Q j r) ∧
        (Critical Q e o s ↔ SameRow Q j e) ∧ (Critical Q e o s ↔ am_mul Q e o H H z)) ∧
      (ExchangeReading Q e o K L U t k t 𝓣 ∧ ProductRule Q e o K L 𝓣 ∧ ChangesSection Q 𝓣) ∧
      (∀ 𝒮, SharedAtom Q e o K L 𝒮 →
        ∃ a b l 𝓤, SectorCensus Q e o 𝒮 a b ∧ IntrinsicSum Q l e b ∧
          OperatorMode Q e o K L U t k l 𝓤 ∧
          ((VariableAtom Q e o K L 𝒮 ∧ ¬ ProductMember Q e o K L 𝒮) ↔ (∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G'))) ∧
      ((∀ j, SectionOrder Q e o K j → ∃ b, (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
        (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
        ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') ∧
      ∀ b, LiveFamily Q o (OperatorGain Q e o 𝓣 b) ↔
        ∃ j, SectionOrder Q e o K j ∧ ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  have ct := rc_succ (rc_succ (count_one w) two) three
  have nt := roc_live w (rc_succ (count_one w) two) three
  obtain ⟨h,_,_,_,third,_⟩ := am_inverse w (am_star_axis w (rc_self w ct)) nt
  obtain ⟨p,twice⟩ := add h h
  obtain ⟨g,neg,_⟩ := (an_group w).inverse e
  obtain ⟨U,rt,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) t
  obtain ⟨x,q,H,xx,rx⟩ := particle_contrast_shell w kc lp (count_one w)
  have critical := (particle_contrast_critical w xx rx).1.mpr am_refl
  have hh := (particle_contrast_critical w xx rx).2.mp critical
  have rh := (particle_order_coordinates w rx).2.1
  obtain ⟨W,hw,_⟩ := (an_group w).inverse H
  have rw := az_diff_axis w rh (am_null w) hw
  have op := particle_weighted_operator w kc lp two three am_unit rh (am_null w) rw
  have select := (particle_contrast_selection w kc lp two three four op third rh rw hh hw).mpr
    (fun _ _ => Iff.rfl)
  have mode := (particle_contrast_mode w kc lp two three four op third twice neg rt rh rw hh hw).mp select
  refine ⟨r,t,k,U,two,three,four,rt,
    (particle_transfer_test w kc lp two three).mpr ⟨am_refl,am_refl,am_refl⟩,
    (particle_report_rates w kc lp two three four rt).mpr ⟨am_refl,am_refl,am_refl,am_refl,am_refl,am_refl⟩,
    turn_exists w,fun _ => particle_spectrum w kc two three,
    fun _ _ _ _ _ _ => particle_contrast_join w kc lp,
    H,W,_,⟨x,q,xx,rx,critical⟩,particle_contrast_shell w kc lp (rc_succ (count_one w) two),
    hh,hw,op,select.1,select.2,(fun _ _ => Iff.rfl),?_,?_,
    (particle_grade_changing w kc lp two three four third twice neg rt).mpr ⟨mode,am_refl⟩,
    particle_grade_primitive w kc lp two three four third twice neg rt mode,
    particle_grade_spectrum w kc lp two three four third twice neg rt mode⟩
  · intro 𝓤 other
    refine ⟨?_,particle_join_rule w kc lp two three four other,
      particle_order_product w kc lp two three four other third,
      particle_contrast_selection w kc lp two three four other third rh rw hh hw,
      particle_contrast_mode w kc lp two three four other third twice neg rt rh rw hh hw,
      fun _ _ _ _ _ => particle_order_anchor w kc lp two three four other third rh rw hh hw⟩
    intro y
    obtain ⟨_,z,hit,_⟩ := (particle_order_change w kc lp two three four other y).1
    exact ⟨z,hit⟩
  intro y j p s z yy ry hit
  obtain ⟨v,hp,zv⟩ := (particle_contrast_diagonal w kc lp two three rh rw hh hw op
    (fun _ _ => Iff.rfl) ry z).mp hit
  exact ⟨⟨v,hp,zv⟩,(particle_contrast_values w two hh yy ry hp zv).1,
    (particle_contrast_critical w yy ry).1,particle_contrast_square w two hh yy ry hp zv⟩

#print axioms particle_contrast_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
