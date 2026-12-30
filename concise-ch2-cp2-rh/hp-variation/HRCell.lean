import HRSide

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p : X}

/-- The live edge determines a discrepancy from the incoming reading,
    the weighted position and the source. Its adjoint gives the next
    position. The same trial works for every test of the cell. -/
theorem hr_drive_cell (w : rw_marked Q e o f M D P)
    (rp : Aligned Q e p) (np : ¬ SameRow Q p o) :
    HRDrive Q e o (fun j => False ∨ j = e) (HKOne Q e o) (HKCell Q e o p) := by
  intro z U x h rz source rx rh
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨u,zx,_⟩ := am_total w rz x
  obtain ⟨v,hu⟩ := plus h u
  obtain ⟨c,add⟩ := plus v (U e)
  have rv := an_sum_axis w rh (am_closed w zx rx) hu
  have rc := an_sum_axis w rv (source e (.inr rfl)) add
  obtain ⟨j,jp⟩ := ap_divide w rp rc np
  have rj := ad_axis w jp
  obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
  obtain ⟨d,rd,_⟩ := am_total w rr x
  obtain ⟨y,dj⟩ := plus d j
  refine ⟨y,j,fun _ => x,fun _ => j,rx,rh,an_sum_axis w (am_closed w rd rx) rj dj,rj,
    ⟨am_refl,r,d,pr,rd,dj⟩,fun _ _ => rx,?_⟩
  rintro ξ η ψ σ ⟨test,k,t,pk,kξ,endTest⟩
  obtain ⟨a,jσ,_⟩ := ap_total w j (σ e)
  obtain ⟨m,xξ,_⟩ := ap_total w x ξ
  obtain ⟨b,zm,_⟩ := am_total w rz m
  obtain ⟨n,Uξ,_⟩ := ap_total w (U e) ξ
  obtain ⟨l,hξ,_⟩ := ap_total w h ξ
  obtain ⟨i,lb⟩ := plus l b
  obtain ⟨q,iq⟩ := plus i n
  obtain ⟨s,qa⟩ := plus q a
  have vξ := ap_add w hξ (ap_linear w xξ zx zm) hu lb
  have cξ := ap_add w vξ Uξ add iq
  have jt := (adjoint_pairing w pk (aq_comm w jp rp) kξ).mp cξ
  have jη := ah_add_right w jt jσ endTest qa
  obtain ⟨g,ab⟩ := plus a b
  obtain ⟨y',gn⟩ := plus g n
  obtain ⟨k',an⟩ := plus a n
  have bk := az_rotate w (an_swap w ab) an gn
  have ik := az_rotate w iq (an_swap w an) qa
  exact ⟨y',l,s,⟨a,m,b,n,g,⟨o,a,rfl,jσ,(zero a).1⟩,
    ⟨o,m,rfl,ap_compat w xξ am_refl (am_rev test) am_refl,(zero m).1⟩,zm,
    ⟨o,n,rfl,ap_compat w Uξ am_refl (am_rev test) am_refl,(zero n).1⟩,ab,gn⟩,
    hξ,jη,az_rotate w lb bk ik⟩

#print axioms hr_drive_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
