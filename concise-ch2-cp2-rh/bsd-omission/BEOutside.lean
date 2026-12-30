import BEFinite

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B R S h g : X}

/-- The projective counts agree at every prime outside one finite
    exception, with no choice of representatives of the readings. -/
def BECommon (Q : X → X → Prop) (e o A B R S : X) : Prop :=
  BVOutside Q e o (fun p => ∀ N T, BUCount Q e o A B p N →
    BUCount Q e o R S p T → SameRow Q N T)

/-- Enlarge both masks to the product of the two masks and the
    exception count. The retained local readings then agree at every
    power, so the size tests agree at every depth. -/
theorem be_outside (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hR : Whole Q e o R) (hS : Whole Q e o S)
    (one : BEOne Q e o A B) (other : BEOne Q e o R S)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (mask' : BUMask Q e o R S g) (ng : ¬ SameRow Q g o)
    (same : BECommon Q e o A B R S) (j : X) :
    BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOFades Q e o (BUCoeff Q e o R S g) j := by
  obtain ⟨hh,⟨b,two,_,bh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨hg,⟨c,two',_,cg⟩,_⟩ := (bu_mask w hR hS).2 g mask'
  obtain ⟨m,hm,nm,agree⟩ := same
  obtain ⟨a,ha,mg⟩ := cd_mul w hm hg
  obtain ⟨d,hd,mh⟩ := cd_mul w hm hh
  obtain ⟨k,hk,gh⟩ := cd_mul w hg hh
  obtain ⟨x,hx,mk⟩ := cd_mul w hm hk
  have left := be_finite w hA hB one two hh bh ha (aq_live w mg nm ng)
    (am_compose w mg gh mk) j
  have right := be_finite w hR hS other two' hg cg hd (aq_live w mh nm nh)
    (am_compose w mh (aq_comm w gh (cd_axis w hh)) mk) j
  refine left.trans (Iff.trans ?_ right.symm)
  refine be_finite_fades w (bu_data w (bu_law w hA hB hx)) (bu_data w (bu_law w hR hS hx))
    (be_finite_compare w hR hS hx (fun _ _ => Iff.rfl) ?_) j
  intro p N T hp keep
  exact agree p hp (fun pm => keep (cd_trans w pm ⟨k,hk,mk⟩)) N T

#print axioms BECommon
#print axioms be_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
