import RHReadingUnit
import RHContactReading
import RHContactUnique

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
variable {H G A B U V R S N T : X → X → Prop}


/-- Each of the five comparison steps preserves the reading under
    every paired change. The mark is in the first slot in RawRead,
    hence the reversed arguments on the chart. -/
theorem raw_path (loop : Q e e) (run : Contact.Reproduce Q e)
    (w : rw_marked Q e o f M D P) (v : ap_value Q e o y x a) :
    RawRead Q e x y a := by
  obtain ⟨axis,q,t,p,aq,et,qp,tx,py⟩ := (calibration_value w).mpr v
  have sym := w.1
  have zero := ra_origin w
  apply raw_of_match sym loop run axis
  intro H G r i j xi ej
  have pair := repeat_paired.mp r
  obtain ⟨u,tu⟩ := pair.1.1 t
  have l := (contact_move_image sym zero aq pair ej).trans
    (contact_move_pair sym zero et pair ej tu)
  have mid := contact_move_image sym zero qp pair tu
  have right := (contact_move_pair sym zero tx pair tu xi).trans
    (contact_move_image sym zero py pair xi)
  have eq := l.trans (mid.trans right)
  exact ⟨fun h => sym _ _ (eq.mpr (sym _ _ h)),fun h => sym _ _ (eq.mp (sym _ _ h))⟩

/-- Reconstruct exactly the later pairing from Q. -/
theorem raw_pair (loop : Q e e) (run : Contact.Reproduce Q e)
    (w : rw_marked Q e o f M D P) (x y a : X) :
    RawRead Q e x y a ↔ ap_value Q e o y x a := by
  refine ⟨?_,raw_path loop run w⟩
  intro h
  obtain ⟨b,v,_⟩ := ap_total w y x
  exact ap_compat w v am_refl am_refl (raw_unique w.1 loop run (raw_path loop run w v) h)

theorem raw_complete (h : DirectionTests Q e) : WholeReading Q e := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  refine (raw_whole h.1 h.2.1).mpr ⟨h.2.2.1,?_⟩
  intro x y
  obtain ⟨a,v,_⟩ := ap_total w y x
  exact ⟨a,raw_path h.2.1 h.2.2.1 w v⟩

/-- A self-paired motion whose square moves the unit distinguishes
    the two orders without using any scalar notation. -/
theorem raw_detect_turn (loop : Q e e) (p : Contact.Paired Q H H)
    (ei : H e i) (step : H i n) (ne : ¬ Contact.Row Q e n) :
    ¬ Contact.Match Q i e e i := by
  intro m
  have ii := (p.2.2 ei ei).mp loop
  have hit := (m H H p n i step ei).mpr ii
  have dir := (p.1.2.2 step e).mp ((p.1.2.2 ei e).mp (.inl (fun _ => Iff.rfl)))
  exact ne (ge_touch (frame_direction.mp dir) loop hit)

/-- An admissible frame must expose a difference between orders
    already on its reference direction. -/
theorem raw_asymmetry (h : DirectionTests Q e) :
    ∃ i, Contact.A Q e i ∧ RawRead Q e e i i ∧ ¬ Contact.Match Q i e e i := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,_,p,ei,step,_,_,ne,_⟩ := an_quarter w en
  have dir := frame_direction.mpr ((p.1.2.2 ei e).mp am_unit)
  exact ⟨i,dir,raw_of_match h.1 h.2.1 h.2.2.1 dir raw_self,
    raw_detect_turn h.2.1 (repeat_paired.mpr p) ei step ne⟩

#print axioms raw_path
#print axioms raw_pair
#print axioms raw_complete
#print axioms raw_detect_turn
#print axioms raw_asymmetry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
