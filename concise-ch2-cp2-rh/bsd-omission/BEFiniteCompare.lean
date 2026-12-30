import BEBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F G : X → X → Prop}
variable {e o f A B C D' h g : X}

/-- Equal prime support and agreement of projective counts at the
    remaining primes suffice to reuse each local repetition and product. -/
theorem be_finite_compare (w : rw_marked Q e o f M D P)
    (hC : Whole Q e o C) (hD : Whole Q e o D') (hg : rc_count Q e o g)
    (support : ∀ p, CountPrime Q e o p → (CountDvd Q e o p h ↔ CountDvd Q e o p g))
    (same : ∀ p N R, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      BUCount Q e o A B p N → BUCount Q e o C D' p R → SameRow Q N R) :
    BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o C D' g) := by
  intro x u v _ _ left right
  refine bu_unique w (bu_law w hC hD hg) ?_ right
  refine left (BUCoeff Q e o C D' g) (fun _ _ => bu_start) ?_
  intro p k d a b y z t block loc prev yz
  refine bu_push block ?_ prev yz
  have hp := block.1
  rcases loc with ⟨ph,yo⟩|⟨keep,N,s,r,read,ns,path⟩
  · exact .inl ⟨(support p hp).mp ph,yo⟩
  obtain ⟨R,other,_⟩ := bu_count w hC hD hp
  have nr := same p N R hp keep read other
  exact .inr ⟨fun pg => keep ((support p hp).mpr pg),R,s,r,other,
    (ag_rows w nr am_refl am_refl).mp ns,path⟩

/-- Transport smallness at the depth of the supplied reading.
    The witness itself provides the repetition count in each direction. -/
theorem be_finite_fades (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (agree : BOAgree Q e o F G) (j : X) :
    BOFades Q e o F j ↔ BOFades Q e o G j := by
  constructor
  · rintro ⟨H,path,thin⟩
    have rev : BOAgree Q e o G F :=
      fun x v u hx nx r l => am_rev (agree x u v hx nx l r)
    exact (bo_replace w out data rev path am_refl).mpr thin
  rintro ⟨H,path,thin⟩
  exact (bo_replace w data out agree path am_refl).mpr thin

theorem be_finite_mask (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hh : rc_count Q e o h) (hg : rc_count Q e o g)
    (support : ∀ p, CountPrime Q e o p → (CountDvd Q e o p h ↔ CountDvd Q e o p g)) (j : X) :
    BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOFades Q e o (BUCoeff Q e o A B g) j := by
  refine be_finite_fades w (bu_data w (bu_law w hA hB hh)) (bu_data w (bu_law w hA hB hg))
    (be_finite_compare w hA hB hg support ?_) j
  intro p N R hp _ left right
  obtain ⟨_,_,_,unique⟩ := bu_count w hA hB hp
  exact am_trans (am_rev (unique p N am_refl left)) (unique p R am_refl right)

#print axioms be_finite_compare
#print axioms be_finite_fades
#print axioms be_finite_mask
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
