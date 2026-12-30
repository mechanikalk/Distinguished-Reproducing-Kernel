import RHPhaseCubic
import RHGramGauge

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
variable {sign : Bool}
variable {A B C : X × X}

/-- Fixing the six normalized entries fixes the entire pencil. -/
theorem gram_characteristic_at (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ab : OutgoingRatio Q e o (hs_form Q e o sign) A B x)
    (ac : OutgoingRatio Q e o (hs_form Q e o sign) A C u)
    (ba : OutgoingRatio Q e o (hs_form Q e o sign) B A y)
    (bc : OutgoingRatio Q e o (hs_form Q e o sign) B C z)
    (ca : OutgoingRatio Q e o (hs_form Q e o sign) C A v)
    (cb : OutgoingRatio Q e o (hs_form Q e o sign) C B t) :
    GramCharacteristic Q e o sign A B C h k ↔ CenteredDet Q e o x u y z v t h k := by
  have single {D E : X × X} {p q : X}
      (one : OutgoingRatio Q e o (hs_form Q e o sign) D E p)
      (two : OutgoingRatio Q e o (hs_form Q e o sign) D E q) : p = q :=
    pin (rw_exact pin (gram_entry_axis w two)) (gram_ratio_single w one two)
  refine ⟨?_,fun vol => ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,vol⟩⟩
  rintro ⟨_,_,_,_,_,_,ab',ac',ba',bc',ca',cb',vol⟩
  cases single ab' ab
  cases single ac' ac
  cases single ba' ba
  cases single bc' bc
  cases single ca' ca
  cases single cb' cb
  exact vol

/-- At zero in the original spectral coordinate the centered parameter
    is minus one. The determinant changes sign, including at rank loss. -/
theorem gram_constant (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (vol : GramNormalized Q e o sign A B C d) (eh : IntrinsicSum Q e h o) :
    GramCharacteristic Q e o sign A B C h k ↔ IntrinsicSum Q d k o := by
  obtain ⟨l,hl,dl⟩ := gram_characteristic_constant w vol eh
  obtain ⟨a,b,c,r,tri⟩ := (gram_normalized_packet w).mp vol
  obtain ⟨s,_,_,_,_,rs,_,_,sum,_⟩ := gram_triangle_identity w tri
  constructor
  · intro hk
    have eq := (rank_cubic_compare w (gram_characteristic_value w tri rs hl)
      (gram_characteristic_value w tri rs hk) sum sum).mpr am_refl
    exact (ag_rows w am_refl eq am_refl).mp dl
  intro dk
  have rl : Aligned Q e l := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,det⟩ := vol
    exact az_diff_axis w (hp_det_axis w det) (am_null w) dl
  have eq : k = l := pin (rw_exact pin rl) (an_unique w dk dl)
  cases eq
  exact hl

#print axioms gram_characteristic_at
#print axioms gram_constant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
