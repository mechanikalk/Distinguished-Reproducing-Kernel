import SignedCalibration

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


/-- Every self-adjoint coefficient occurs before the contact test.
    The witnesses are constructed using only the marked rows. -/
theorem hs_trial (w : rw_marked Q e o f M D P) (rr : am_star Q e o r r) :
    ∃ Z K, rpb_test Q o Z ∧ hs_channel Q e o Z K ∧
      ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t := by
  let W := fun x y v t => ∃ u, am_mul Q e o r x u ∧ rmv Q e o u y v t
  have ra := am_star_axis w rr
  have base := (rpb_realizes w).1
  have p : rpb_test Q o W := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x y v
      obtain ⟨u,rx,_⟩ := am_total w ra x
      obtain ⟨t,m⟩ := rmv_total w u y v
      exact ⟨t,u,rx,m⟩
    · rintro k x a y v t b nk ⟨u,rx,m⟩ ⟨s,rs,g⟩ xa
      exact base.2.1 nk m g (ad_compare w nk rx rs xa)
    · rintro y v t ⟨u,ro,m⟩
      have uo := (am_zero w ro).mpr (.inr am_refl)
      exact base.2.2.1 (rmv_change w m uo am_refl am_refl am_refl)
    rintro x y v k t z ⟨u,rx,m⟩ ⟨s,ry,a,b,kx,as',kb⟩
    obtain ⟨c,ar,_⟩ := am_total w kx.1 r
    have ku := ah_right w kx rr rx ar
    exact base.2.2.2 m ⟨c,b,ku,am_compose w ar ry as',kb⟩
  have move : ∀ {x u y v t}, am_mul Q e o r x u → W x y v t → rmv Q e o u y v t := by
    rintro x u y v t rx ⟨s,rs,m⟩
    exact rmv_change w m (am_congr w rs rx am_refl am_refl) am_refl am_refl am_refl
  rcases rt_decide w with on|off
  · exact ⟨W,rf_partner Q W e,p,(hs_channel_raw w p).mpr (.inr ⟨on,fun _ _ _ => Iff.rfl⟩),move⟩
  exact ⟨W,rf_value Q W e,p,.inl ⟨off,fun _ _ _ => Iff.rfl⟩,move⟩

/-- The stationary response passes the four tests and retains every
    input contact. It has no missing contact anywhere. -/
theorem hs_stationary_trial (w : rw_marked Q e o f M D P) :
    ∃ Z K, rpb_test Q o Z ∧ hs_channel Q e o Z K ∧
      (∀ x y, Links K x y) ∧ ¬ rax_admits Q e Z := by
  obtain ⟨Z,K,p,h,move⟩ := hs_trial w am_star_zero
  have all (x y : X) : Links K x y :=
    (hs_scaled_links w p move h am_star_zero (x := x) (u := o) am_zero_left).mpr (.inl am_refl)
  exact ⟨Z,K,p,h,all,fun a => ra_origin w e (((hs_response_admission w p h).mpr a o e).mpr (all o e))⟩

/-- The negative unit gives precisely the opposite incidence, which
    has its own marked presentation. The response fails admission on Q. -/
theorem hs_negative_trial (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    ∃ Z K, rpb_test Q o Z ∧ hs_channel Q e o Z K ∧
      (∀ {x u y v t}, am_mul Q e o n x u → Z x y v t → rmv Q e o u y v t) ∧
      Equivalent (po_flip Q o) (Links K) ∧ ¬ rax_admits Q e Z := by
  have nn := an_self w en
  obtain ⟨Z,K,p,h,move⟩ := hs_trial w nn
  refine ⟨Z,K,p,h,move,?_,?_⟩
  · intro x y
    obtain ⟨u,xu,_⟩ := (an_group w).inverse x
    obtain ⟨v,yv,_⟩ := (an_group w).inverse y
    have m := (an_map w).1
    have d := (rb_hit w.1 m yv x).trans (m.2.2 xu (an_swap w yv))
    have test := hs_scaled_links w p move h nn ((an_left w en).mpr xu) (y := y)
    exact d.trans ⟨fun hit => test.mpr (.inr hit),
      fun hit => (test.mp hit).resolve_left (an_axis w en).2⟩
  intro a
  have d := (hs_response_admission w p h).mpr a
  exact an_distinct w en (am_rev ((hs_scale_exact w p move h nn).mp d))

#print axioms hs_trial
#print axioms hs_stationary_trial
#print axioms hs_negative_trial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
