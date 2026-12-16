import RowAreaRule
import RowAreaBridge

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

/-- The four response tests leave one self-adjoint scalar. Move
    the scalar from the coefficient of the displacement to its first
    label. This includes the identically zero coefficient. -/
theorem hs_response_scale (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z) :
    ∃ r, am_star Q e o r r ∧ ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t := by
  obtain ⟨r,rr,scale⟩ := rpb_scalar w p
  refine ⟨r,rr,?_⟩
  intro x u y v t rx m
  obtain ⟨i,b,coef,ix,vb⟩ := rpb_include w p m
  obtain ⟨a,vy,_⟩ := ap_total w v y
  obtain ⟨_,au,_⟩ := am_total w vy.1 u
  have eq := am_assoc w (scale coef vy) rx ix au
  exact ⟨a,b,vy,am_move w au am_refl am_refl (am_rev eq),vb⟩

/-- Local comparison against the canonical displacement suffices.
    No global inverse of the label scaling is needed. -/
theorem hs_scaled_action (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) :
    rf_action Q Z x y v z ↔ rf_action Q (rmv Q e o) u y v z := by
  constructor
  · rintro ⟨t,vt,read⟩
    refine ⟨t,move rx vt,?_⟩
    intro k i j ti kj
    obtain ⟨a,ta⟩ := p.1 x y t
    obtain ⟨b,kb⟩ := p.1 x y k
    have ai := rmv_unique w (move rx ta) ti
    have bj := rmv_unique w (move rx kb) kj
    intro B test h
    have s := (read ta kb) B test h
    have s' := test.1 a b i (fun _ _ g _ => ai g) s
    exact test.2.1 i b j (fun _ _ g _ => bj g) s'
  rintro ⟨t,vt,read⟩
  obtain ⟨a,va⟩ := p.1 x y v
  have at' := rmv_unique w (move rx va) vt
  refine ⟨a,va,?_⟩
  intro k i j ai kj
  exact read (rmv_change w (move rx ai) am_refl am_refl at' am_refl) (move rx kj)

theorem hs_scaled_read (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) :
    rf_reproduce Q (rf_action Q Z x y) v z ↔
      rf_reproduce Q (rf_action Q (rmv Q e o) u y) v z := by
  constructor
  · intro read k i j vi kj
    exact read ((hs_scaled_action w p move rx).mpr vi) ((hs_scaled_action w p move rx).mpr kj)
  intro read k i j vi kj
  exact read ((hs_scaled_action w p move rx).mp vi) ((hs_scaled_action w p move rx).mp kj)

theorem hs_scaled_value (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) :
    rf_value Q Z e x y z ↔ ac_compact Q e o u y z :=
  (hs_scaled_read w p move rx).trans (raq_compact w (raq_canonical w))

theorem hs_scaled_inverse (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) (c : ac_compact Q e o u y a) :
    rf_inverse Q (rf_action Q Z x y) e z ↔ ac_recip Q e o a z := by
  refine Iff.trans ?_ (raq_inverse w (raq_canonical w) c)
  constructor
  · rintro (⟨blank,read⟩|read)
    · exact .inl ⟨blank,(hs_scaled_read w p move rx).mp read⟩
    exact .inr ((hs_scaled_read w p move rx).mp read)
  rintro (⟨blank,read⟩|read)
  · exact .inl ⟨blank,(hs_scaled_read w p move rx).mpr read⟩
  exact .inr ((hs_scaled_read w p move rx).mpr read)

#print axioms hs_response_scale
#print axioms hs_scaled_action
#print axioms hs_scaled_read
#print axioms hs_scaled_value
#print axioms hs_scaled_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
