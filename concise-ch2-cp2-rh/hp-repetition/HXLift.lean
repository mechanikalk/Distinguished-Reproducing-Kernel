import HWReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i x z v t s : X} {K L : X → X → X → Prop}

/-- Testing the returned trial against itself gives the response mass
    as minus the shift times the positive input mass. Their quotient
    supplies a real square root before either sign is selected. -/
theorem hx_lift (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (root : HWRoot Q e o K L i x z v t s) :
    ∃ h d, am_star Q e o h h ∧ am_mul Q e o i h d ∧ am_mul Q e o d d z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,copy,twin,_,hit⟩ := root
  obtain ⟨_,Φ,Ρ,_,_,pair,slope,_⟩ := hit
  obtain ⟨_,_,run,last⟩ := pair.1
  obtain ⟨_,_,mass,pos,_⟩ := slope
  have field := hr_field w copy.1.2.1.2.2.1 twin.2.2.1 run
  obtain ⟨_,test,blank⟩ := hr_closed w field field.1 last.1
  obtain ⟨_,_,_,response,input,prod,add⟩ := hr_strip w twin.1 test
  have balance := (ag_rows w am_refl am_refl (ap_unique w blank (ap_zero w _))).mp add
  have zm := am_move w prod am_refl (hr_pair_same w twin.1 input mass) am_refl
  obtain ⟨r,zr,_⟩ := (an_group w).inverse z
  obtain ⟨_,em,ii⟩ := id hi
  have rm := am_compose w (sign_mul w em zr) zm (sign_mul w em (an_swap w balance))
  have square := (ht_mass (φ:=Ρ) w twin.1 response).1
  obtain ⟨h,star,hh⟩ := ro_quot w pos.1 square pos.2 rm
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  exact ⟨h,d,star,ih,aq_quad w ii hh ih ih (sign_mul w em (an_swap w zr))⟩

#print axioms hx_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
