import SignedSwitchScale
import SignedReadBoth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}


/-- Read one table consistently in either direction. The direction is
    shared by all entries. Nothing tests for contact at the unit. -/
def hs_either (Q : X → X → Prop) (e o : X) (Z : X → X → X → X → Prop)
    (K : X → X → X → Prop) :=
  (∀ x y z, K x y z ↔ rf_value Q Z e x y z) ∨
  (∀ x y z, K x y z ↔ ∃ t, IntrinsicSum Q x t o ∧ rf_inverse Q (rf_action Q Z t y) e z)

theorem hs_forget_direction (h : hs_channel Q e o Z K) : hs_either Q e o Z K :=
  h.imp And.right And.right

theorem hs_split_direction (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_either Q e o Z K) :
    hs_channel Q e o Z K ∨
      ((Q e e ∧ (∀ x y z, K x y z ↔ rf_value Q Z e x y z)) ∨
       (¬ Q e e ∧ (∀ x y z, K x y z ↔ rf_partner Q Z e x y z))) := by
  rcases rt_decide w with on|off
  · exact h.elim (fun k => .inr (.inl ⟨on,k⟩)) (fun l => .inl (.inr ⟨on,l⟩))
  rcases h with k|l
  · exact .inl (.inl ⟨off,k⟩)
  exact .inr (.inr ⟨off,fun x y z => (l x y z).trans (hs_opposite_read w p).symm⟩)

/-- Exact return leaves only two possibilities. The switched one
    takes the reciprocal of every entry of the admitted table. -/
theorem hs_either_cases (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_either Q e o Z K) (d : Equivalent Q (Links K)) :
    (hs_channel Q e o Z K ∧ rax_admits Q e Z) ∨
    (¬ rax_admits Q e Z ∧ ∃ L, hs_channel Q e o (rmv Q e o) L ∧
      ∀ x y z, K x y z ↔ ∃ t, L x y t ∧ ac_recip Q e o t z) := by
  rcases hs_split_direction w p h with chosen|sw
  · exact .inl ⟨chosen,(hs_response_admission w p chosen).mp d⟩
  obtain ⟨r,rr,move⟩ := hs_response_scale w p
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have rn := hs_switched_scale w p rr move d en sw
  have scaled {x u : X} (xu : IntrinsicSum Q x u o) : am_mul Q e o r x u :=
    am_move w ((an_left w en).mpr xu) (am_rev rn) am_refl am_refl
  have canon := raq_canonical w
  refine .inr ⟨?_,?_⟩
  · intro a
    obtain ⟨t,z⟩ := p.1 e e e
    have to' := rmv_unique w (move (scaled en) z) (rmv_collapse w en)
    have blank := rmv_change w (((rax_admission w).mp a).2 z) am_refl am_refl am_refl to'
    exact an_not_two w ((rmv_singular w (ap_scalar w am_unit)).mp ⟨e,am_one_live w,blank⟩)
  rcases sw with ⟨on,k⟩|⟨off,l⟩
  · refine ⟨ac_partner Q e o,(hs_channel_raw w (rpb_realizes w).1).mpr
      (.inr ⟨on,fun _ _ _ => (raq_partner w canon).symm⟩),?_⟩
    intro x y z
    obtain ⟨u,xu,_⟩ := (an_group w).inverse x
    exact (k x y z).trans ((hs_scaled_value w p move (scaled xu)).trans
      (hs_opposite_back w (an_swap w xu)))
  refine ⟨ac_compact Q e o,.inl ⟨off,fun _ _ _ => (raq_compact w canon).symm⟩,?_⟩
  intro x y z
  obtain ⟨u,xu,_⟩ := (an_group w).inverse x
  exact (l x y z).trans ((hs_scaled_partner w p move (scaled xu)).trans
    (hs_opposite_cells w (an_swap w xu)))

/-- Any admitted channel is given by the corresponding recovered
    arithmetic on this very presentation. -/
theorem hs_admitted_cells (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) (a : rax_admits Q e Z) :
    (¬ Q e e ∧ (∀ x y z, K x y z ↔ ac_compact Q e o x y z)) ∨
    (Q e e ∧ (∀ x y z, K x y z ↔ ac_partner Q e o x y z)) := by
  have c := (rax_admission w).mp a
  rcases (hs_channel_raw w p).mp h with ⟨off,k⟩|⟨on,l⟩
  · exact .inl ⟨off,fun x y z => (k x y z).trans (raq_compact w c)⟩
  exact .inr ⟨on,fun x y z => (l x y z).trans (raq_partner w c)⟩

#print axioms hs_either
#print axioms hs_forget_direction
#print axioms hs_split_direction
#print axioms hs_either_cases
#print axioms hs_admitted_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
