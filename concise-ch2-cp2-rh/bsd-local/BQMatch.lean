import BQArea
import BQRead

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
variable {K L : X → X → X → Prop}


variable {g h A B D' E F G H J N R S T U V W Y Z : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Compare the signed difference between the side length and the
    number of affine hits with the diagonal at any candidate shift.
    This comparison needs no projective interpretation. -/
theorem bq_match (w : rw_marked Q e o f M D P)
    (rp : Aligned Q e p) (ep : IntrinsicSum Q e p R) (ae : IntrinsicSum Q a e N)
    (rs : Aligned Q e s) (val : HVAt Q (HVNext Q e o (HVId e o) p) s s t b) :
    IntrinsicSum Q a t p ↔ BIShift Q e o (HVNext Q e o (HVId e o) p) s e N := by
  obtain ⟨u,Rs⟩ := (an_group w).reversible.toProbeSum.total R s
  have tu := ((bq_unique w rp rs ep Rs).mp val).1
  have Rt := (ag_rows w am_refl am_refl (am_rev tu)).mp Rs
  have law := bq_shift (F:=N) w rp rs ep Rt am_unit am_one_left am_one_left (an_swap w ep)
  exact Iff.trans ⟨fun h => defect_assoc w (an_swap w ae) h ep,
    fun nt => an_swap w (az_difference w nt ep (an_swap w ae))⟩ law.symm

theorem bq_affine (w : rw_marked Q e o f M D P)
    (rp : Aligned Q e p) (ep : IntrinsicSum Q e p R) (NT : IntrinsicSum Q N T R)
    (single : ∀ b, BQCount Q e o p c b → SameRow Q N b)
    (pp : am_mul Q e o p p m) (read : CountRead Q e o (BQHit Q e o p c) m a l) :
    IntrinsicSum Q a T p ∧
    ∀ s t b, Aligned Q e s → HVAt Q (HVNext Q e o (HVId e o) p) s s t b →
      (IntrinsicSum Q a t p ↔ BIShift Q e o (HVNext Q e o (HVId e o) p) s e N) := by
  obtain ⟨r,ar⟩ := (an_group w).reversible.toProbeSum.total a e
  have ae := (ag_rows w am_refl am_refl (single r ⟨m,a,l,pp,read,ar⟩)).mpr ar
  exact ⟨an_swap w (az_difference w NT ep (an_swap w ae)),fun _ _ _ => bq_match w rp ep ae⟩

#print axioms bq_match
#print axioms bq_affine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
