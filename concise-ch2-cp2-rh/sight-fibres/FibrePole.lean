import FibreGeometry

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


variable {h : X}

/-- At a vanishing denominator the two cubes cannot agree. -/
theorem fibre_blank (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q a n o)
    (coords : FibreCoordinates Q e o a n k h x y b) (ho : SameRow Q h o) :
    ¬ FibreSingular Q e o b := by
  intro bad
  have eq := (fibre_measured w neg coords).2.2.mp bad
  exact fibre_nonblank w neg coords (am_trans eq ho) ho

/-- The unit against itself realizes the reciprocal pole. The successive
    doublings are 2, 4, 8. The new constant is the square of 4. -/
def FibrePole (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∃ i j k n b, IntrinsicSum Q e e i ∧ IntrinsicSum Q i i j ∧ IntrinsicSum Q j j k ∧
    am_mul Q e o j j b ∧ ap_value Q e o e e e ∧ K e e k ∧ L e e o ∧
    IntrinsicSum Q e n o ∧ FibreCoordinates Q e o e n k o o j b ∧
    FibrePoint Q e o b o j ∧ ¬ FibreSingular Q e o b ∧ ¬ SameRow Q b o

theorem fibre_pole (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    FibrePole Q e o K L := by
  have g := an_group w
  obtain ⟨n,en⟩ := g.reversible.onto e o
  obtain ⟨i,ri,two,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨j,rj,four,_⟩ := ah_sum w ri ri
  obtain ⟨k,_,eight,_⟩ := ah_sum w rj rj
  obtain ⟨b,jj,_⟩ := am_total w rj j
  have ii := (ri_double w two).mpr four
  have ij := (ri_double w two).mpr eight
  have ee := ap_scalar w (am_unit (e := e))
  have ek := (kc _ _ _).mpr ⟨e,ee,i,j,two,ii,ij⟩
  have eo := (lc _ _ _).mpr ⟨e,n,o,ee,en,⟨o,o,en,am_zero_left,am_zero_left⟩,
    .inl ⟨am_refl,am_refl⟩⟩
  have coords : FibreCoordinates Q e o e n k o o j b :=
    ⟨i,o,j,two,en,⟨j,ii,ij⟩,⟨o,am_zero_left,am_zero_left⟩,am_zero_right w ri,
      (g.reversible.toProbeSum.zero (ra_origin w) j).1,eight,jj⟩
  have good := fibre_blank w en coords am_refl
  exact ⟨i,j,k,n,b,two,four,eight,jj,ee,ek,eo,en,coords,(fibre_measured w en coords).1,
    good,fun z => good ((fibre_singular w).mpr z)⟩

#print axioms fibre_blank
#print axioms FibrePole
#print axioms fibre_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
