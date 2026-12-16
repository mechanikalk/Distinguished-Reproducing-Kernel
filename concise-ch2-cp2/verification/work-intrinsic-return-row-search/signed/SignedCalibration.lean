import SignedScaledLinks
import RowAreaObserve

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

/-- Any retained contact fixes the nonzero scale. Compare the original
    and scaled pairing on the unit axis, then cancel their live value. -/
theorem hs_scale_overlap (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rr : am_star Q e o r r)
    (nz : ¬ SameRow Q r o) (xy : Q x y) (old : Links K x y) : SameRow Q r e := by
  have ra := am_star_axis w rr
  obtain ⟨u,rx,_⟩ := am_total w ra x
  have uy := ((hs_scaled_links w p move h rr rx).mp old).resolve_left nz
  obtain ⟨a,v,_⟩ := ap_total w x y
  obtain ⟨b,ra',_⟩ := am_total w ra a
  have ae := (ap_contact v).mp xy
  have be := (ap_contact (ap_linear w v rx ra')).mp uy
  have ba := (ac_level w (am_closed w ra' v.1) v.1 ae).mpr be
  have live : ¬ SameRow Q a o := fun ao => ra_origin w e ((ao e).mp ae)
  exact (am_cancel w live (aq_comm w ra' v.1) (am_one_right w v.1)).mpr ba

/-- A shared contact and any missing output contact recover the
    complete incidence relation. The two witnesses need no marked names. -/
theorem hs_contact_exact (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) :
    Equivalent Q (Links K) ↔
      (∃ x y, Q x y ∧ Links K x y) ∧ (∃ a b, ¬ Links K a b) := by
  constructor
  · intro d
    obtain ⟨k,ke⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
    exact ⟨⟨k,e,ke,(d k e).mp ke⟩,o,e,fun z => ra_origin w e ((d o e).mpr z)⟩
  rintro ⟨⟨x,y,xy,old⟩,a,b,gap⟩
  obtain ⟨r,rr,move⟩ := hs_response_scale w p
  obtain ⟨u,ra,_⟩ := am_total w (am_star_axis w rr) a
  have nz : ¬ SameRow Q r o := fun ro =>
    gap ((hs_scaled_links w p move h rr ra).mpr (.inl ro))
  exact (hs_scale_exact w p move h rr).mpr (hs_scale_overlap w p move h rr nz xy old)

/-- Even a one-sided inclusion, in the direction from the output
    back to the input, forces equality. Its proof finds a live output
    contact by taking the inverse of the nonzero response scale. -/
theorem hs_no_extra (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) :
    Equivalent Q (Links K) ↔ ∀ x y, Links K x y → Q x y := by
  refine ⟨fun d x y => (d x y).mpr,?_⟩
  intro sub
  have gap : ¬ Links K o e := fun h' => ra_origin w e (sub o e h')
  obtain ⟨r,rr,move⟩ := hs_response_scale w p
  have ra := am_star_axis w rr
  have nz : ¬ SameRow Q r o := fun ro =>
    gap ((hs_scaled_links w p move h rr (am_zero_right w ra)).mpr (.inl ro))
  obtain ⟨s,_,_,_,rs,_⟩ := am_inverse w ra nz
  obtain ⟨k,ke⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
  have sk : Links K s k := (hs_scaled_links w p move h rr rs).mpr (.inr (w.1 _ _ ke))
  exact (hs_contact_exact w p h).mpr ⟨⟨s,k,sub s k sk,sk⟩,o,e,gap⟩

/-- The response passes the original admissibility test exactly when
    the one output reproduces the incidence. The reverse direction
    works for every origin representative. -/
theorem hs_response_admission (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) :
    Equivalent Q (Links K) ↔ rax_admits Q e Z := by
  constructor
  · intro d
    obtain ⟨r,rr,move⟩ := hs_response_scale w p
    have re := (hs_scale_exact w p move h rr).mp d
    apply (rax_admission w).mpr
    exact ⟨p.1,fun z => move (am_move w am_one_left (am_rev re) am_refl am_refl) z⟩
  intro rule
  have g := (rax_admission w).mp rule
  have move : ∀ {x u y v t}, am_mul Q e o e x u → Z x y v t → rmv Q e o u y v t := by
    intro x u y v t xu z
    have eq := am_congr w am_one_left xu am_refl am_refl
    exact rmv_change w (g.2 z) eq am_refl am_refl am_refl
  exact (hs_scale_exact w p move h am_star_one).mpr am_refl

theorem hs_cycle_from_links (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) :
    Equivalent Q (Links K) ↔ ∀ n z, rf_cycle Q Z e n → Z n e e z → Origin Q z := by
  constructor
  · intro d
    exact ((hs_response_admission w p h).mp d o (ra_origin w)).2
  intro cycle
  exact (hs_response_admission w p h).mpr ((rax_admission w).mpr (rax_force w ⟨p,cycle⟩))

#print axioms hs_scale_overlap
#print axioms hs_contact_exact
#print axioms hs_no_extra
#print axioms hs_response_admission
#print axioms hs_cycle_from_links
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
