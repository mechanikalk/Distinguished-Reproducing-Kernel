import RHObliqueTrace
import RHObliqueAdjoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d q r t z : X} {sign : Bool}
variable {A B C E : X × X}

/-- The difference of an oblique projection and its adjoint. -/
def ObliqueSkew (Q : X → X → Prop) (e o : X) (sign : Bool) (A B : X × X) :=
  CarrierDiff Q (Oblique Q e o sign A B) (Oblique Q e o sign B A)

theorem oblique_square_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ab : hs_form Q e o sign A B d) (nd : ¬ SameRow Q d o)
    (tr : CarrierTrace Q e o f (Chain (Oblique Q e o sign A B) (Oblique Q e o sign A B)) z) :
    z = e :=
  (oblique_trace w pin ab nd).mp (carrier_trace_map (fun _ _ h => (oblique_idempotent w).mp h) tr)

theorem oblique_skew_split (w : rw_marked Q e o f M D P)
    (ce : hs_form Q e o sign C E d) (nd : ¬ SameRow Q d o)
    (tr : CarrierTrace Q e o f (Chain (ObliqueSkew Q e o sign A B) (Oblique Q e o sign C E)) z) :
    ∃ a b, CarrierTrace Q e o f (Chain (Oblique Q e o sign A B) (Oblique Q e o sign C E)) a ∧
      CarrierTrace Q e o f (Chain (Oblique Q e o sign B A) (Oblique Q e o sign C E)) b ∧
      IntrinsicSum Q b z a :=
  carrier_diff_before w (fun _ _ h => h) (fun _ _ => oblique_out w)
    (fun _ => oblique_total w ce nd) (fun _ _ => oblique_out w)
    (fun h g => oblique_add w h g) tr

/-- Both squares have unit trace. The two mixed terms each contribute
    the reciprocal reading, giving tr((R − S)²) + 2r = 2. -/
theorem oblique_skew_square (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o sign A.1 A.2 B.1 B.2 q t) (live : ¬ hs_form Q e o sign A B o)
    (rt : am_mul Q e o r t e)
    (tr : CarrierTrace Q e o f (Chain (ObliqueSkew Q e o sign A B) (ObliqueSkew Q e o sign A B)) z) :
    ∃ c d, IntrinsicSum Q r r c ∧ IntrinsicSum Q e e d ∧ IntrinsicSum Q c z d := by
  obtain ⟨⟨i,j,_,_,ab,ba,_⟩,_⟩ := (gram_read (A₁:=A) (A₂:=B) w).mp read
  have rev : ¬ hs_form Q e o sign B A o := fun h => live (hs_swap w h am_star_zero)
  have ni : ¬ SameRow Q i o := fun h => live ((hs_zero w ab).mp h)
  have nj : ¬ SameRow Q j o := fun h => rev ((hs_zero w ba).mp h)
  have nt : ¬ SameRow Q t o := fun h => am_one_live w ((am_zero w rt).mpr (.inr h))
  have unique {x : X} (xt : am_mul Q e o x t e) : SameRow Q x r :=
    (am_cancel w nt (am_reverse w xt) (am_reverse w rt)).mpr am_refl
  obtain ⟨a,b,first,second,bz⟩ := carrier_diff_after w
    (S:=Oblique Q e o sign A B) (H:=Oblique Q e o sign B A)
    (fun _ _ h => h) (fun _ _ => oblique_out w) tr
  obtain ⟨_,_,rr,sr,one⟩ := oblique_skew_split w ab ni first
  obtain ⟨_,_,rs,ss,two⟩ := oblique_skew_split w ba nj second
  have sr' := unique ((oblique_norm_trace w pin (hs_read_swap w read) rev).mp sr)
  have rs' := unique ((oblique_norm_trace w pin read live).mp rs)
  have ra : IntrinsicSum Q r a e :=
    (ag_rows w sr' am_refl (by cases oblique_square_trace w pin ab ni rr; exact am_refl)).mp one
  have eb : IntrinsicSum Q e b r :=
    (ag_rows w (by cases oblique_square_trace w pin ba nj ss; exact am_refl) am_refl rs').mp two
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,rc⟩ := add r r
  obtain ⟨d,ed⟩ := add e e
  obtain ⟨x,rb⟩ := add r b
  have xz := defect_assoc w rb bz ra
  have xe := defect_assoc w rb (an_swap w eb) rc
  exact ⟨c,d,rc,ed,defect_assoc w (an_swap w xe) xz ed⟩

#print axioms ObliqueSkew
#print axioms oblique_square_trace
#print axioms oblique_skew_split
#print axioms oblique_skew_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
