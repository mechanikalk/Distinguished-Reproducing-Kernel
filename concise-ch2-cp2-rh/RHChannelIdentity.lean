import RHChannels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f t n x m k z h y p v u l : X}
variable {a b : X × X}

/-- If P = m + t*H before a channel step of norm n, then the updated
    pair satisfies P' = n*m + t*H'. -/
theorem channel_invariant (w : rw_marked Q e o f M D P)
    (rt : Aligned Q e t) (rn : Aligned Q e n)
    (step : Channel Q e o t n a b) (th : am_mul Q e o t a.2 x)
    (hp : IntrinsicSum Q m x a.1) (nm : am_mul Q e o n m k) :
    ∃ y, am_mul Q e o t b.2 y ∧ IntrinsicSum Q k y b.1 := by
  obtain ⟨_,d,tn,cp,nh,pd⟩ := step
  obtain ⟨_,tp,_⟩ := am_total w rt a.1
  obtain ⟨_,np,_⟩ := am_total w rn a.1
  obtain ⟨_,td,_⟩ := am_total w rt d
  obtain ⟨y,ty,_⟩ := am_total w rt b.2
  obtain ⟨_,mul,_⟩ := am_total w rt n
  have nx := az_exchange w mul (aq_comm w mul rn) nh th td
  have split := ad_right w (an_group w) tn tp np cp
  exact ⟨y,ty,az_rotate w (ag_distrib w hp nm nx np)
    (an_swap w (ag_distrib w pd tp td ty)) (an_swap w split)⟩

/-- Eliminate H from U + H = P + V and P = m + t*H.
    For t = z + 1 this gives t*U = (z*P + t*V) + m. -/
theorem core_identity (w : rw_marked Q e o f M D P)
    (tz : IntrinsicSum Q z e t) (th : am_mul Q e o t h y)
    (hp : IntrinsicSum Q m y p) (vh : ∃ x, IntrinsicSum Q p v x ∧ IntrinsicSum Q u h x)
    (tv : am_mul Q e o t v l) :
    ∃ r s, am_mul Q e o t u r ∧ am_mul Q e o z p s ∧
      ∃ x, IntrinsicSum Q s l x ∧ IntrinsicSum Q x m r := by
  obtain ⟨b,pv,uh⟩ := vh
  have rt := ad_axis w th
  have rz := az_diff_axis w am_unit rt (an_swap w tz)
  obtain ⟨r,tu,_⟩ := am_total w rt u
  obtain ⟨s,zp,_⟩ := am_total w rz p
  obtain ⟨_,tp,_⟩ := am_total w rt p
  obtain ⟨_,tb,_⟩ := am_total w rt b
  obtain ⟨x,sl⟩ := (an_group w).reversible.toProbeSum.total s l
  have sp := ad_right w (an_group w) tz zp am_one_left tp
  have px := az_rotate w (an_swap w sp) sl (ag_distrib w pv tp tv tb)
  exact ⟨r,s,tu,zp,x,sl,az_difference w px (an_swap w (ag_distrib w uh tu th tb))
    (an_swap w hp)⟩

#print axioms channel_invariant
#print axioms core_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
