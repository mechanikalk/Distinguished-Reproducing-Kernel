import RHVolumeMotion
import RHVolumeSpread
import RHSidePacket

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
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}

/-- The volume belongs to any alternating form on these coordinates.
    Its squared norm is read from the Gram determinant and the unit value. -/
theorem volume_gram (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) (sign : Bool)
    (law : AlternatingVolume Q e o ν)
    (ax : hp_coords Q e o f A x) (by' : hp_coords Q e o f B y) (cz : hp_coords Q e o f C z) :
    ∃ I J N l a k b p r t,
      hp_gram_column Q e o sign A.1 x B.1 y C.1 z A.1 x I ∧
      hp_gram_column Q e o sign A.1 x B.1 y C.1 z B.1 y J ∧
      hp_gram_column Q e o sign A.1 x B.1 y C.1 z C.1 z N ∧
      ν (e,o,o) (o,e,o) (o,o,e) l ∧ ν A B C a ∧
      am_star Q e o l k ∧ am_star Q e o a b ∧ am_mul Q e o l k p ∧
      hp_det Q e o I J N r ∧ am_mul Q e o a b t ∧ am_mul Q e o p r t := by
  obtain ⟨l,rl,unit,scale⟩ := volume_classification w pin law
  obtain ⟨I,J,N,d,_,r,k,p,a,b,t,aa,bb,cc,det,_,_,gram,lk,norm,ld,ab,at',pr⟩ :=
    hp_gram_total w sign ax by' cz rl
  exact ⟨I,J,N,l,a,k,b,p,r,t,aa,bb,cc,(unit _).mpr rfl,(scale _ _ _ d a det).mpr ld,
    lk,ab,norm,gram,at',pr⟩

/-- Incidence and the whole common perpendicular, including a nonzero
    pole whose signed self-pairing vanishes. -/
theorem join_pole (w : rw_marked Q e o f M D P)
    (pol : hp_polar Q e o f sign A x B y T p) :
    hs_pair Q e o sign A.1 x T.1 p o ∧ hs_pair Q e o sign B.1 y T.1 p o ∧
    (hp_same Q T (o,o,o) ↔ hp_same Q A (o,o,o) ∨ ∃ k, hp_smul Q e o k A B) ∧
    (¬ hp_same Q T (o,o,o) → ∀ c z,
      (hs_pair Q e o sign c z A.1 x o ∧ hs_pair Q e o sign c z B.1 y o) ↔
        ∃ k, hs_smul Q e o k (T.1,p) (c,z)) := by
  obtain ⟨_,ab,ct⟩ := pol.2.2.2
  obtain ⟨ap,bp⟩ := hp_incidence w pol.1 pol.2.1 pol.2.2.1 ab ct
  refine ⟨ap,bp,(hp_zero w ct).trans (hp_dependence w pol.1.1 pol.2.1.1 ab),?_⟩
  intro live c z
  constructor
  · rintro ⟨ca,cb⟩
    obtain ⟨_,_,cz⟩ := hp_resolve w (hs_args w ca).1 z
    exact hp_complement w pol live cz ca cb
  rintro ⟨k,kt,kp⟩
  have zero := am_zero_right w (ad_axis w kt)
  exact ⟨hs_first w (hs_swap w ap am_star_zero) kt kp zero,
    hs_first w (hs_swap w bp am_star_zero) kt kp zero⟩

/-- A total preserving correspondence needs no matrix, linearity or
    surjectivity hypothesis. Its matrix acts on poles by the adjoint
    determinant times the matrix image. -/
theorem volume_motion (w : rw_marked Q e o f M D P)
    {R : (X × X) → (X × X) → Prop} (law : hs_preserves Q e o sign R)
    (all : hs_defined Q e R) :
    ∃ F G H d m, hp_det Q e o F G H d ∧ am_star Q e o d m ∧ am_mul Q e o d m e ∧
      (∀ S T : X × X, hp_action Q e o f F G H S T ↔ Aligned Q e S.1 ∧ hs_close Q R S T) ∧
      ∀ A x B y T p, hp_polar Q e o f sign A x B y T p →
        ∃ U u V v Z s W q, hp_mulVec Q e o F G H A U ∧ hp_mulVec Q e o F G H B V ∧
          hp_mulVec Q e o F G H T Z ∧ hp_coords Q e o f Z s ∧
          hp_polar Q e o f sign U u V v W q ∧ hp_smul Q e o m Z W ∧ am_mul Q e o m s q := by
  obtain ⟨F,G,H,d,m,det,dm,unit,keep,graph⟩ := hp_unitary_of w law all
  refine ⟨F,G,H,d,m,det,dm,unit,graph,?_⟩
  intro A x B y T p pol
  obtain ⟨U,u,au,uu,_⟩ := hp_vec_coords w det pol.1
  obtain ⟨V,v,bv,vv,_⟩ := hp_vec_coords w det pol.2.1
  obtain ⟨Z,s,tz,zs,_⟩ := hp_vec_coords w det pol.2.2.1
  obtain ⟨W,q,right⟩ := hp_polar_total w sign uu vv
  exact ⟨U,u,V,v,Z,s,W,q,au,bv,tz,zs,right,hp_unitary_covariance w det keep pol right au bv tz zs dm⟩

#print axioms volume_gram
#print axioms join_pole
#print axioms volume_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
