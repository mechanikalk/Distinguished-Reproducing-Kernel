import SignedSwitch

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


/-- The same scalar response can be read on the opposite incidence.
    This operation preserves both ordered output predicates. -/
theorem hs_transfer_response (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (rr : am_star Q e o r r)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t) :
    ∃ Y, rpb_test (po_flip Q o) o Y ∧
      (∀ {x u y v t}, am_mul (po_flip Q o) e o r x u → Y x y v t → rmv (po_flip Q o) e o u y v t) ∧
      (∀ x y z, rf_value Q Z e x y z ↔ rf_value (po_flip Q o) Y e x y z) ∧
      (∀ x y z, rf_partner Q Z e x y z ↔ rf_partner (po_flip Q o) Y e x y z) := by
  have g := hs_flip_marked w
  have ra := am_star_axis w rr
  have a := ap_scalar w ra
  have s := aq_star g (hs_flip_value w a) (hs_flip_value w (ap_swap w a rr))
  obtain ⟨Y,_,q,_,other⟩ := hs_trial g s
  have back := (an_flip w).2.1
  refine ⟨Y,q,other,?_,?_⟩
  · intro x y z
    obtain ⟨u,rx,_⟩ := am_total w ra x
    refine (hs_scaled_value w p move rx).trans (Iff.trans ?_
      (hs_scaled_value g q other (hs_flip_product w rx)).symm)
    exact ⟨hs_flip_compact w,fun h => au_compact back (hs_flip_compact g h)⟩
  intro x y z
  obtain ⟨u,rx,_⟩ := am_total w ra x
  refine (hs_scaled_partner w p move rx).trans (Iff.trans ?_
    (hs_scaled_partner g q other (hs_flip_product w rx)).symm)
  exact ⟨hs_flip_partner w,fun h => au_partner back (hs_flip_partner g h)⟩

/-- Converse to the switched example. When the readout has been
    exchanged, exact return forces the negative unit on rows. -/
theorem hs_switched_scale (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (rr : am_star Q e o r r)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (d : Equivalent Q (Links K)) (en : IntrinsicSum Q e n o)
    (sw : (Q e e ∧ (∀ x y z, K x y z ↔ rf_value Q Z e x y z)) ∨
      (¬ Q e e ∧ (∀ x y z, K x y z ↔ rf_partner Q Z e x y z))) : SameRow Q r n := by
  have g := hs_flip_marked w
  obtain ⟨Y,q,other,left,right⟩ := hs_transfer_response w p rr move
  have loop := (an_flip w).1
  have h : hs_channel (po_flip Q o) e o Y K := by
    apply (hs_channel_raw g q).mpr
    rcases sw with ⟨on,k⟩|⟨off,k⟩
    · exact .inl ⟨fun l => loop.mp l on,fun x y z => (k x y z).trans (left x y z)⟩
    exact .inr ⟨loop.mpr off,fun x y z => (k x y z).trans (right x y z)⟩
  have a := ap_scalar w (am_star_axis w rr)
  have s := aq_star g (hs_flip_value w a) (hs_flip_value w (ap_swap w a rr))
  have ra := am_star_axis g s
  have nz : ¬ SameRow (po_flip Q o) r o := fun ro => ra_origin w e
    ((d o e).mpr ((hs_scaled_links g q other h s (am_zero_right g ra)).mpr (.inl ro)))
  obtain ⟨k,ke⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
  have ek := w.1 _ _ ke
  have rk := ((hs_scaled_links g q other h s (am_one_right g ra)).mp ((d e k).mp ek)).resolve_left nz
  obtain ⟨v,kv,_⟩ := (an_group w).inverse k
  have m := (an_map w).1
  have nk := (rb_hit w.1 m kv n).mpr ((m.2.2 en kv).mp ek)
  have na := (an_axis g (((an_flip w).2.2.1 e n o).mpr en)).1
  exact (mi_rows w.1 m).mp ((ac_level g ra na nk).mpr rk)

#print axioms hs_transfer_response
#print axioms hs_switched_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
