import BYsNear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h r ρ t u a d g p x z : X} {C : X → Prop}

/-- At a repeated input the contact law fixes every nontrivial output.
    At distinct inputs the two signs at r either recover the old
    position or give a line through it and the true tangent output. -/
theorem bys_start (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (free : BUFree Q e o A B C r)
    (tan : BCuChord Q e o A B r ρ r ρ t u a d)
    (form : BCuQuot Q e o A r r g) (pair : IntrinsicSum Q ρ ρ p)
    (law : am_mul Q e o a p g)
    (near : BYsNear Q e o A B C r x) (line : BULine Q e o A B r x z) :
    (SameRow Q r x ∧ SameRow Q r z) ∨ C z ∨ BYsNear Q e o A B C t z := by
  rcases hs_row_cases w r x with rx|nx
  · rcases hs_row_cases w r z with rz|nz
    · exact .inl ⟨rx,rz⟩
    obtain ⟨_,_,_,contact⟩ := byr_contact w tan.1
      (byr_move w line am_refl (am_rev rx) am_refl)
    obtain ⟨pt,other,_,_,_,lx,lu,lz,_,_,xu,sum,mm⟩ := byr_turn w contact
    have hit := bcu_quot_switch w hA hB pt other nz lx lu lz pt.1 xu sum mm form pair
    have grp := an_group w
    have ny := byr_live w hA hB mask nh closed free pt
    have np : ¬ SameRow Q p o := fun po =>
      ny (ri_half_unique w pair (grp.reversible.toProbeSum.zero (ra_origin w) o).1 po)
    have rp := zr_axis w (zr_add w pt.2.1 pt.2.1 pair)
    have eq := (am_cancel w np (aq_comm w law rp) (aq_comm w hit rp)).mpr am_refl
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rr,st,aa⟩ := tan
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rr',sz,bb⟩ := contact
    exact .inr (.inr (.inl (grp.cancel ((ag_rows w (grp.single rr rr') am_refl am_refl).mp st)
      sz (am_congr w aa bb eq eq))))
  rcases near with rx|⟨c,cc,old⟩
  · exact (nx rx).elim
  obtain ⟨_,_,_,_,first⟩ := byr_first w tan.1 old
  obtain ⟨_,_,_,_,second⟩ := byr_first w first.2.1 (byr_swap w line)
  rcases bdr_sign w first.1 second.2.1 with eq|opp
  · exact .inr (.inl (closed.2.1 c z cc (bcu_third w (byr_exchange w first) second
      (fun xr => nx (am_rev xr)) am_refl eq).1))
  have hit := byr_shift w hA hB (byr_exchange w (byr_turn w first)) tan
    (byr_exchange w second) opp nx (.inl nx) (.inr (.inr ⟨g,p,form,pair,law⟩))
  exact .inr (.inr (.inr ⟨c,cc,byr_rotate w (byr_swap w hit)⟩))

#print axioms bys_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
