import LabelStabilizer
import LabelAxis

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R M D P M' D' P' : X → X → Prop}
variable {K L K' L' : X → X → X → Prop} {e o f i p g : X}

/-- Equality of restrictions to a recovered line is directional agreement.
Testing all positions then determines equality of the original rows. -/
def LabelAgreementLaw (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∀ (H : X → Prop) k,
    let T := thermal_rebuild_trace (PairedOutputs Q e o K L) H
    TraceOnlyPair T k →
    let B := fun x y => T x y k
    let W := LabelCoefficients Q e o k
    (∀ d, Aligned Q e d → ¬ SameRow Q d o →
      (∀ x y, Aligned Q e x → am_mul Q e o d x y → (W x ↔ W y)) → SameRow Q d e) ∧
    (∀ b, ¬ SameRow Q b o → ∀ x y,
      (∀ z, LabelLine B b z → (B x z ↔ B y z)) ↔ Concise.NativeIncidencePlane.Same Q b x y) ∧
    ∀ x y, (∀ z, B x z ↔ B y z) ↔ SameRow Q x y

theorem label_agreement_law (w : rw_marked Q e o f M D P)
    (fib : LabelFibreLaw Q e o K L) (axis : LabelAxisLaw Q e o K L) :
    LabelAgreementLaw Q e o K L := by
  intro H k T only B W
  obtain ⟨⟨a,wa⟩,_,eq,_⟩ := fib H k only
  have restrict : ∀ b, ¬ SameRow Q b o → ∀ x y p,
      ap_value Q e o x b p → (∀ z, LabelLine B b z → (B x z ↔ B y z)) →
      ap_value Q e o y b p := by
    intro b nb x y p xp agree
    obtain ⟨q,yq,_⟩ := ap_total w y b
    obtain ⟨line,formula⟩ := axis H k only b nb
    have pq : ¬ SameRow Q p o ↔ ¬ SameRow Q q o := by
      apply (formula x p xp).1.symm.trans
      apply Iff.trans _ (formula y q yq).1
      constructor
      · rintro ⟨z,l,h⟩
        exact ⟨z,l,(agree z l).mp h⟩
      rintro ⟨z,l,h⟩
      exact ⟨z,l,(agree z l).mpr h⟩
    rcases ro_cases w p with po|np
    · rcases ro_cases w q with qo|nq
      · exact ap_compat w yq am_refl am_refl (am_trans qo (am_rev po))
      exact False.elim (pq.mpr nq po)
    obtain ⟨d,dp⟩ := ap_divide w xp.1 yq.1 np
    have rd := ad_axis w dp
    have nd : ¬ SameRow Q d o := fun do' => pq.mp np ((am_zero w dp).mpr (.inl do'))
    suffices de : SameRow Q d e from
      ap_compat w yq am_refl am_refl (am_congr w dp am_one_left de am_refl)
    apply label_stabilizer w wa rd nd
    intro u v ru du
    obtain ⟨c,cp⟩ := ap_divide w xp.1 ru np
    obtain ⟨m,rm,_,mc,_⟩ := am_star_total w (ad_axis w cp)
    obtain ⟨z,mz,_⟩ := am_total w rm b
    have xz := ah_right w xp mc mz (aq_comm w cp xp.1)
    obtain ⟨j,dc,_⟩ := am_total w rd c
    obtain ⟨l,jp,_⟩ := am_total w (am_closed w dc (ad_axis w cp)) p
    obtain ⟨t,cq,_⟩ := am_total w (ad_axis w cp) q
    have tv := am_trans (am_rev (am_assoc w (aq_comm w dc (ad_axis w cp)) dp jp cq))
      (am_assoc w dc cp jp du)
    have yz := ah_right w yq mc mz (aq_comm w (am_move w cq am_refl am_refl tv) yq.1)
    exact (eq x z u xz).symm.trans
      ((agree z ((line z).mpr ⟨m,mz⟩)).trans (eq y z v yz))
  refine ⟨fun _ => label_stabilizer w wa,?_,?_⟩
  · intro b nb x y
    constructor
    · intro h
      obtain ⟨p,xp,_⟩ := ap_total w x b
      exact ap_equal w (fun ob => nb ((am_is_zero w).mp ob)) xp (restrict b nb x y p xp h)
    intro same z lz
    obtain ⟨m,mz⟩ := ((axis H k only b nb).1 z).mp lz
    obtain ⟨p,yp,_⟩ := ap_total w y b
    obtain ⟨j,_,mj,_⟩ := am_star_total w (ad_axis w mz)
    obtain ⟨r,pj,_⟩ := am_total w yp.1 j
    exact (eq _ _ _ (ah_right w (ap_change w yp same) mj mz pj)).trans
      (eq _ _ _ (ah_right w yp mj mz pj)).symm
  intro x y
  constructor
  · intro h z
    rcases ro_cases w z with zo|nz
    · have xz := ap_compat w (ap_swap w (ap_zero w x) am_star_zero) am_refl (am_rev zo) am_refl
      have yz := ap_compat w (ap_swap w (ap_zero w y) am_star_zero) am_refl (am_rev zo) am_refl
      exact (xz.2 am_one_left).trans (yz.2 am_one_left).symm
    obtain ⟨p,xp,_⟩ := ap_total w x z
    have yp := restrict z nz x y p xp (fun t _ => h t)
    exact (xp.2 am_one_left).trans (yp.2 am_one_left).symm
  intro xy z
  obtain ⟨p,xp,_⟩ := ap_total w x z
  exact (eq _ _ _ xp).trans (eq _ _ _ (ap_compat w xp xy am_refl am_refl)).symm

#print axioms label_agreement_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
