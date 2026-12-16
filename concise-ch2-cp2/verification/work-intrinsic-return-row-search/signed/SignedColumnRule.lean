import SignedTransportLabel
import SignedColumnJoint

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
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}

/-- A test on one proposed output table. Only positions in the scalar
    unit column must supply a full row of names. There is no assumption
    about uniqueness, about other cells, or about a reference partition. -/
def hs_column_rule (Q : X → X → Prop) (e o : X) (U : X → X → X → Prop) :=
  (∀ z, hs_transport Q (fun x y => U x y z)) ∧
  (∀ a, Aligned Q e a → ∃ z, ∀ t, SameRow Q z t → U a e t) ∧
  hs_trace_column Q e o U ∧
  ∃ i j, am_star Q e o i j ∧ IntrinsicSum Q i j o ∧ am_mul Q e o i j e ∧
    hs_turn_column Q e o i j U

/-- A level of either output is constant under the adjoint exchange. -/
theorem hs_levels_transport (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (z : X) :
    hs_transport Q (fun x y => K x y z) ∧ hs_transport Q (fun x y => L x y z) := by
  have shift {T : X → X → X → Prop} (cells : ∀ x y, ∃ a, T x y a ∧
      ∀ b, T x y b ↔ SameRow Q a b)
      (x y a : X) (h : ∃ b, T x y b ∧ T a e b) : T x y z ↔ T a e z := by
    obtain ⟨b,l,r⟩ := h
    obtain ⟨c,_,left⟩ := cells x y
    obtain ⟨d,_,right⟩ := cells a e
    have cd := am_trans ((left b).mp l) (am_rev ((right b).mp r))
    exact (left z).trans (Iff.trans ⟨am_trans (am_rev cd),am_trans cd⟩ (right z).symm)
  constructor
  · apply (hs_transport_iff w).mpr
    intro x y a h
    exact shift (hs_output_rows w (.inl first)) x y a
      (hs_value_cells w first second h (ap_scalar w h.1)).1
  apply (hs_transport_iff w).mpr
  intro x y a h
  exact shift (hs_output_rows w (.inr second)) x y a
    (hs_value_cells w first second h (ap_scalar w h.1)).2

theorem hs_column_necessary (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, U x y z ↔ ac_compact Q e o x y z) : hs_column_rule Q e o U := by
  have l : ∀ x y z, ac_partner Q e o x y z ↔ ac_partner Q e o x y z := fun _ _ _ => Iff.rfl
  have cells := hs_output_rows w (.inl k)
  have self : hs_pattern Q U U := ⟨cells,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨i,j,_,ij,opp,unit,test⟩ := hs_column_joint w k l
  obtain ⟨turn,read⟩ := (test U self).mp (fun _ _ _ => Iff.rfl)
  refine ⟨fun z => (hs_levels_transport w k l z).1,?_,read,i,j,ij,opp,unit,turn⟩
  intro a _
  obtain ⟨z,_,row⟩ := cells a e
  exact ⟨z,fun t => (row t).mpr⟩

/-- The trace test and the turn fix every scalar output. Transfer then
    recovers all cells, including their sets of output names. -/
theorem hs_column_select (w : rw_marked Q e o f M D P) :
    hs_column_rule Q e o U ↔ ∀ x y z, U x y z ↔ ac_compact Q e o x y z := by
  refine ⟨?_,hs_column_necessary w⟩
  rintro ⟨carry,rows,read,i,j,ij,opp,unit,turn⟩
  have k : ∀ x y z, ac_compact Q e o x y z ↔ ac_compact Q e o x y z := fun _ _ _ => Iff.rfl
  have ne : ¬ SameRow Q i j := fun h =>
    am_one_live w ((am_zero w unit).mpr (.inl ((an_fixed w opp).mp h)))
  have ri := ad_axis w unit
  obtain ⟨n,ii,_⟩ := am_total w ri i
  have en := an_swap w (ag_distrib w opp ii unit (am_zero_right w ri))
  have std := hs_compact_turn w k ii ((an_right w en ri).mpr opp)
  have total (a : X) (ra : Aligned Q e a) : ∃ r, U a e r := by
    obtain ⟨r,h⟩ := rows a ra
    exact ⟨r,h r am_refl⟩
  have col (a z : X) (ra : Aligned Q e a) : U a e z ↔ ac_compact Q e o a e z := by
    obtain ⟨b,h,row⟩ := hs_output_rows w (.inl k) a e
    have eq {r : X} (g : U a e r) :=
      hs_column_two_inputs w k ij ne std total turn read ra h g
    refine ⟨fun g => (row z).mpr (eq g),?_⟩
    intro g
    obtain ⟨r,cover⟩ := rows a ra
    exact cover z (am_trans (am_rev (eq (cover r am_refl))) ((row z).mp g))
  intro x y z
  obtain ⟨a,xy,_⟩ := ap_total w x y
  have compact := (hs_column_necessary w k).1 z
  exact (hs_transport_reduce w (carry z) xy).trans
    ((col a z xy.1).trans (hs_transport_reduce w compact xy).symm)

#print axioms hs_column_rule
#print axioms hs_levels_transport
#print axioms hs_column_necessary
#print axioms hs_column_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
