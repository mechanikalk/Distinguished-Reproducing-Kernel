import OPCorrectionDonor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Read the correction 1+r·a at exponent one. The comparison gives
    d·l ≡ 2u·l modulo r, and r misses the common factor l. -/
theorem op_correction_compare (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r t)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s p) (gg : IntrinsicSum Q g g p)
    (hd : rc_count Q e o d) (hu : rc_count Q e o u) (uu : IntrinsicSum Q u u v)
    (hl : rc_count Q e o l) (free : ¬ CountDvd Q e o r l)
    (dl : am_mul Q e o d l k) (ul : am_mul Q e o u l a)
    (sig : OPCorrection Q e o r t x k a) : CongruentCount Q e o r d v := by
  obtain ⟨ha,y,b,c,xk,ra,eb,yc⟩ := sig
  have hc := count_add w (count_one w) (count_mul w hr.1 ha ra) eb
  have hv := count_add w hu hu uu
  obtain ⟨z,_,vl⟩ := cd_mul w hv hl
  have aa := ad_right w (an_group w) uu ul ul vl
  have kz := op_linear_compare w hr rr hg rg eg hs se rs gg ha ra eb xk
    (rpow_one w (cd_axis w hc)) am_one_left aa yc
  exact op_residue_cancel w hr hl free hd hv (aq_comm w dl (cd_axis w hl))
    (aq_comm w vl (cd_axis w hl)) kz

#print axioms op_correction_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
