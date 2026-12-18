import RHFrameRebuild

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- Reopen the contact tests at a fixed mark. The response contains
    the same unit, a unique origin, a canonical displacement up to row
    equality, both faces and the proof of exact calibration. -/
theorem frame_at_mark (acc : FrameAccess Q e) (check : FrameProbe Q e) :
    ∃ o f K, hs_member K (hs_dual K)
      (ZonalObject Q e o f K ∧
        (∀ x, Origin Q x ↔ x=o) ∧ (∀ x, FrameShift Q e x e ↔ x=o) ∧
        (∀ i a D, sgl_frame Q i a D → a=o) ∧
        (∀ a D, sgl_frame Q e a D → ∀ x u y, D x u → FrameShift Q e x y → SameRow Q u y) ∧
        (∀ A B, pmv_pair Q A B → ∀ x y u v, A x u → B y v →
          ∀ t, ent_kernel Q e x y t ↔ ent_kernel Q e u v t) ∧
        (∀ U, Equivalent Q (Links U) → hs_unit U e →
          (∀ i, hs_unit U i → SameRow (Links U) e i) →
          ((∃ x y z, hs_rebuild U x y z) ↔ FrameAccess Q e)) ∧
        ∃ b c, IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
          ∀ u v i j, Concise.ContactInput.observe Q e
            (hs_rescale Q e o u (rgc_eval Q e o i)) (hs_rescale Q e o v (rgc_partner Q e o j)) ↔
            u=e ∧ v=e ∧ i=c ∧ j=c) := by
  obtain ⟨o,fr⟩ := frame_access_open acc
  obtain ⟨K,L,sol,pin,_,_,dual,f,saved⟩ := frame_history_link fr check
  subst L
  have ret := (frame_unit_iff acc).mpr check
  obtain ⟨a,b,c,zero,ee,be,_⟩ := hs_exact_equations sol
  have eq := (frame_origin_iff fr a).mp zero
  subst a
  obtain ⟨_,_,_,_,w⟩ := frame_history_mark fr check
  exact ⟨o,f,K,(hs_member_rule sol _).mp
    ⟨hs_member_read saved,frame_origin_iff fr,frame_origin_shift fr,
      fun _ _ _ other => frame_origin_unique fr other,
      fun _ _ other _ _ _ => frame_agree other,frame_paired acc ret,
      fun _ d u coh => frame_rebuild_iff d u coh pin ret,
      b,c,ee,be,hs_exact_four_parameters w pin ee be⟩⟩

/-- The comparison and orbit use the original mark, even though the
    input named only Q. A proof is needed before it is recorded. -/
theorem frame_seed_return (h : FrameSeed Q) :
    ∃ e o f K, hs_member K (hs_dual K)
      (ZonalObject Q e o f K ∧ FrameAccess Q e ∧ FrameUnit Q e ∧
       (FrameSeed Q ↔ Concise.ContactInput.datum Q) ∧ FrameSeed Q) := by
  obtain ⟨e,acc,check⟩ := h
  obtain ⟨o,f,K,saved⟩ := frame_at_mark acc check
  have obj := (hs_member_read saved).1
  have sol := (hs_shared_recover obj.1).1
  exact ⟨e,o,f,K,(hs_member_rule sol _).mp
    ⟨obj,acc,(frame_unit_iff acc).mpr check,frame_seed_iff,e,acc,check⟩⟩

theorem frame_seed_model :
    ∃ (X : Type) (Q : X → X → Prop), FrameSeed Q ∧
      ∃ e o f K, hs_member K (hs_dual K)
        (ZonalObject Q e o f K ∧ FrameAccess Q e ∧ FrameUnit Q e ∧
         (FrameSeed Q ↔ Concise.ContactInput.datum Q) ∧ FrameSeed Q) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  have seed := frame_seed_iff.mpr h
  exact ⟨X,Q,seed,frame_seed_return seed⟩

#print axioms frame_at_mark
#print axioms frame_seed_return
#print axioms frame_seed_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
