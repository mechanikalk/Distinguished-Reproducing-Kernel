import ThermalModeCut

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

/-- Translation by a measured sum commutes with every product
    cut. The two families on the right account for all possible
    intervals on the left, even if the cut was absent initially. -/
theorem thermal_entropy_cut (w : rw_marked Q e o f M D P)
    (bd : IntrinsicSum Q B d A) (fr : am_mul Q e o F R N)
    (first : ∃ x, hs_pair Q e o true e x e x F)
    (next : ∃ x, hs_pair Q e o true e x e x R) :
    EntropyBand Q e o A N l u ↔
      ∃ m n p q, EntropyBand Q e o d F m n ∧ EntropyBand Q e o B R p q ∧
        IntrinsicSum Q m p l ∧ IntrinsicSum Q n q u := by
  have db := an_swap w bd
  constructor
  · rintro ⟨i,j,band,ai,aj⟩
    obtain ⟨x,y,c,t,one,two,xc,yt⟩ := (thermal_band_add w first next fr).mp band
    obtain ⟨m,dx⟩ := (an_group w).reversible.toProbeSum.total d x
    obtain ⟨n,dy⟩ := (an_group w).reversible.toProbeSum.total d y
    obtain ⟨p,bc⟩ := (an_group w).reversible.toProbeSum.total B c
    obtain ⟨q,bt⟩ := (an_group w).reversible.toProbeSum.total B t
    exact ⟨m,n,p,q,⟨x,y,one,dx,dy⟩,⟨c,t,two,bc,bt⟩,
      raq_medial w db xc dx bc ai,raq_medial w db yt dy bt aj⟩
  rintro ⟨m,n,p,q,⟨x,y,one,dx,dy⟩,⟨c,t,two,bc,bt⟩,mp,nq⟩
  obtain ⟨i,xc⟩ := (an_group w).reversible.toProbeSum.total x c
  obtain ⟨j,yt⟩ := (an_group w).reversible.toProbeSum.total y t
  exact ⟨i,j,thermal_band_join one two fr xc yt,
    raq_medial w dx bc db xc mp,raq_medial w dy bt db yt nq⟩

/-- A small interval at the product gives a small interval
    for each factor. This transfers precision without finding
    a new count ceiling for the quotient. -/
theorem thermal_cut_precision (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (bd : IntrinsicSum Q B d A) (fr : am_mul Q e o F R N)
    (first : ∃ x, hs_pair Q e o true e x e x F)
    (next : ∃ x, hs_pair Q e o true e x e x R)
    (small : ∃ l u z v, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l z u ∧
      am_mul Q e o m z v ∧ ro_less Q e o v e) :
    ∃ l u z v, EntropyBand Q e o d F l u ∧ IntrinsicSum Q l z u ∧
      am_mul Q e o m z v ∧ ro_less Q e o v e := by
  obtain ⟨l,u,z,v,band,lz,mz,ve⟩ := small
  obtain ⟨a,b,p,q,one,two,ap,bq⟩ := (thermal_entropy_cut w bd fr first next).mp band
  obtain ⟨j,aj⟩ := (an_group w).reversible.onto a b
  obtain ⟨i,ai⟩ := (an_group w).reversible.toProbeSum.total a z
  obtain ⟨s,mj,_⟩ := am_total w (ad_axis w mz) j
  have pi := az_rotate w (an_swap w ap) ai lz
  have pq := thermal_entropy_overlap w two two
  obtain ⟨k,pb⟩ := (an_group w).reversible.toProbeSum.total p b
  have ku := thermal_le_add w pq (thermal_le_same w am_refl) pb (an_swap w bq)
  have bi := thermal_le_cancel w pb pi ku
  exact ⟨a,b,j,s,one,aj,mj,thermal_le_lt w (thermal_le_scale w (roc_nonnegative w cm)
    (thermal_le_cancel w aj ai bi) mj mz) ve⟩

#print axioms thermal_entropy_cut
#print axioms thermal_cut_precision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
