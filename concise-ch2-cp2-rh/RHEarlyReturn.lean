import RHEarlyPlacement
import RHReadingPair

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


/-- Obtain a blank and a reversible step without any diagonal,
    placement, asymmetry or growth requirement. -/
theorem early_prepare (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (tr : ContactTransport Q R S)
    (fe : R f e) (ej : R e j) (jj : Q j j)
    (quiet : ∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) :
    hs_perp_motion Q R ∧ ∃ o T, Origin Q o ∧ Slide Q f T ∧ T o e ∧
      ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  have off : ¬ ∀ t, Contact.A Q e t := fun all => quiet f e fe e (all f) loop
  have rot := contact_perp sym loop off run tr ej jj quiet
  obtain ⟨o,zero⟩ := reading_blank sym loop rot fe run both m fy ye
  have cover := contact_cover sym loop zero rot fe run both (fun x =>
    (raw_projection sym loop whole x).imp
      (fun _ r => ⟨frame_direction.mp r.1,(frame_directional sym).mp r.2⟩))
  obtain ⟨u,ou⟩ := m.1 o
  have row := contact_land sym loop zero rot fe both m fy ye ou
  have sat := contact_saturate m
  have step : ∃ z, M o z ∧ SameRow Q z e := ⟨u,ou,row⟩
  exact ⟨rot,o,_,zero,early_slide sym loop zero rot fe run cover both sat step,
    ⟨e,step,am_refl⟩,cover⟩

/-- This is the forward direction of the new criterion. It is
    replayed independently of the older chart and the cubic tables. -/
theorem early_recover (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (tr : ContactTransport Q R S)
    (fe : R f e) (ej : R e j) (jj : Q j j)
    (quiet : ∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (sep : ∃ x y, ¬ Contact.Match Q x y y x)
    (move : ∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e) : DirectionTests Q e := by
  obtain ⟨rot,_,_,zero,slide,oe,cover⟩ := early_prepare sym loop whole tr fe ej jj quiet both m fy ye
  have diag := (early_balance sym loop zero rot fe whole cover both slide oe).mpr ⟨sep,move⟩
  have place := early_transport sym loop zero rot fe whole cover both slide oe diag
  exact ⟨sym,loop,((raw_whole sym loop).mp whole).1,raw_projection sym loop whole,
    R,S,f,j,tr,fe,ej,jj,quiet,both,⟨M,y,m,fy,ye⟩,place⟩

/-- A single self-paired orbit can supply both distinctions.
    The same change acts in both slots and preserves every direction. -/
theorem early_orbit (loop : Q e e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) :
    (∃ x y, ¬ Contact.Match Q x y y x) ∧ (∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e) := by
  obtain ⟨H,i,n,b,p,ei,step,nb,be,ne⟩ := turn
  have q := repeat_paired.mp p
  exact ⟨⟨i,e,raw_detect_turn loop p ei step ne⟩,
    ⟨n,_,_,ne,sc_join q q,⟨i,ei,step⟩,⟨b,nb,be⟩⟩⟩

#print axioms early_prepare
#print axioms early_recover
#print axioms early_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
