import ThermalOuterIncrements

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Express the signed numerator 1-R on the same scale as the
    means with numerator R-1. -/
theorem thermal_opposite_mean (w : rw_marked Q e o f M D P)
    (uk : rpow_at Q e o u k R) (kx : am_mul Q e o k x p)
    (rp : IntrinsicSum Q R p e) :
    ∃ c, IntrinsicSum Q x c o ∧ CountMean Q e o u k c := by
  obtain ⟨c,xc⟩ := (an_group w).reversible.onto x o
  obtain ⟨z,kc,_⟩ := am_total w (ad_axis w kx) c
  have pz := ag_distrib w xc kx kc (am_zero_right w (ad_axis w kx))
  exact ⟨c,xc,R,z,uk,kc,ro_back w rp pz⟩

/-- Compare both increments directly with the raw readings
    at the inner endpoint. No integral or sign convention for
    a loss coefficient occurs in the slope comparison. -/
theorem thermal_inner_increments (w : rw_marked Q e o f M D P)
    (pt : ro_positive Q e o t) (pu : ro_positive Q e o u)
    (et : ro_less Q e o e t) (ue : ro_less Q e o u e) (ut : am_mul Q e o u t e)
    (pj : ro_positive Q e o j) (pn : ro_positive Q e o n)
    (pk : ro_positive Q e o k) (cn : rc_count Q e o n)
    (jn : IntrinsicSum Q j n m)
    (kn : IntrinsicSum Q k n l)
    (uk : rpow_at Q e o u k R) (ul : rpow_at Q e o u l S)
    (ja : CountMean Q e o t j a) (mb : CountMean Q e o t m b)
    (na : am_mul Q e o n a F) (nb : am_mul Q e o n b I)
    (kx : am_mul Q e o k x p) (rp : IntrinsicSum Q R p e) (nx : am_mul Q e o n x U)
    (ly : am_mul Q e o l y h) (sh : IntrinsicSum Q S h e) (ny : am_mul Q e o n y B)
    (af : IntrinsicSum Q A F I) (yb : IntrinsicSum Q Y B U) :
    ro_less Q e o Y A ∧ ro_less Q e o B F := by
  have law := an_group w
  obtain ⟨c,xc,kc⟩ := thermal_opposite_mean w uk kx rp
  obtain ⟨d,yd,ld⟩ := thermal_opposite_mean w ul ly sh
  obtain ⟨v,av⟩ := law.reversible.onto a b
  obtain ⟨z,cz⟩ := law.reversible.onto c d
  obtain ⟨g,ag⟩ := law.reversible.toProbeSum.total a d
  have zv := thermal_compare_blocks w pt pu et ue ut pj pk cn pn jn kn ja mb kc ld av cz
  have pg := thermal_compare_starts w pt pu et ue ut pj (ro_rise w pk.1 pn kn) ja ld ag
  have ya := (thermal_translate w (an_swap w yd) (an_swap w ag)).mpr ((ro_pos_iff w).mp pg)
  have yz := az_difference w (an_swap w yd) (an_swap w xc) cz
  obtain ⟨i,nz,_⟩ := am_total w (ad_axis w na) z
  obtain ⟨j',nv,_⟩ := am_total w (ad_axis w na) v
  have iy := law.cancel (ag_distrib w yz ny nz nx) (an_swap w yb) am_refl
  have ja' := law.cancel (ag_distrib w av na nv nb) (an_swap w af) am_refl
  exact ⟨ro_lt_rows w ((ro_dilate w pn nz nv).mp zv) iy ja',(ro_dilate w pn ny na).mp ya⟩

#print axioms thermal_opposite_mean
#print axioms thermal_inner_increments
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
