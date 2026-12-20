import ThermalCutPosition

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

/-- Every finite enclosure splits at every measured cut.
    Induct on the construction of the original enclosure.
    The cut may lie strictly inside either part of a join. -/
theorem thermal_band_cut (w : rw_marked Q e o f M D P)
    (band : RadialBand Q e o H l u)
    (hx : ∃ x, hs_pair Q e o true e x e x h) (ky : ∃ y, hs_pair Q e o true e y e y k)
    (hk : am_mul Q e o h k H) :
    ∃ a b c d, RadialBand Q e o h a b ∧ RadialBand Q e o k c d ∧
      IntrinsicSum Q a c l ∧ IntrinsicSum Q b d u := by
  refine thermal_band_induct band (fun h' l' u' => ∀ x y,
    (∃ a, hs_pair Q e o true e a e a x) → (∃ b, hs_pair Q e o true e b e b y) →
    am_mul Q e o x y h' →
    ∃ a b c d, RadialBand Q e o x a b ∧ RadialBand Q e o y c d ∧
      IntrinsicSum Q a c l' ∧ IntrinsicSum Q b d u') ?_ ?_ h k hx ky hk
  · exact fun _ _ _ _ _ cell lo hi _ _ ax ay mul => thermal_cell_cut w cell lo hi ax ay mul
  intro h' k' H' a b c d L U left ih right ik prod ac bd x y ax ay xy
  obtain ⟨X',hx'⟩ := ax
  obtain ⟨Y',hy'⟩ := ay
  obtain ⟨_,_,cell,_⟩ := thermal_band_edges w left
  rcases thermal_cut_position w (compact_positive w hx') (thermal_cell_read w cell).1
      (compact_positive w hy') xy prod with ⟨z,az,xz,zk⟩ | ⟨z,az,zh,yz⟩
  · obtain ⟨p,q,r,s,xband,zband,pr,qs⟩ := ih x z ⟨X',hx'⟩ az xz
    obtain ⟨i,rc⟩ := (an_group w).reversible.toProbeSum.total r c
    obtain ⟨j,sd⟩ := (an_group w).reversible.toProbeSum.total s d
    exact ⟨p,q,i,j,xband,thermal_band_join zband right zk rc sd,
      az_rotate w pr rc ac,az_rotate w qs sd bd⟩
  obtain ⟨p,q,r,s,yband,zband,pr,qs⟩ := ik y z ⟨Y',hy'⟩ az yz
  obtain ⟨i,ra⟩ := (an_group w).reversible.toProbeSum.total r a
  obtain ⟨j,sb⟩ := (an_group w).reversible.toProbeSum.total s b
  exact ⟨i,j,p,q,thermal_band_join zband left zh ra sb,yband,
    an_swap w (az_rotate w pr ra (an_swap w ac)),an_swap w (az_rotate w qs sb (an_swap w bd))⟩

/-- The joined enclosures are exactly the pointwise sums
    of the enclosures of the two factors. -/
theorem thermal_band_add (w : rw_marked Q e o f M D P)
    (hx : ∃ x, hs_pair Q e o true e x e x h) (ky : ∃ y, hs_pair Q e o true e y e y k)
    (hk : am_mul Q e o h k H) :
    RadialBand Q e o H l u ↔
      ∃ a b c d, RadialBand Q e o h a b ∧ RadialBand Q e o k c d ∧
        IntrinsicSum Q a c l ∧ IntrinsicSum Q b d u := by
  constructor
  · exact fun band => thermal_band_cut w band hx ky hk
  rintro ⟨a,b,c,d,first,next,ac,bd⟩
  exact thermal_band_join first next hk ac bd

/-- Compare any two measurement schemes on one diagonal,
    including unrelated factorizations of different lengths. -/
theorem thermal_band_overlap (w : rw_marked Q e o f M D P)
    (left : RadialBand Q e o H l u) (right : RadialBand Q e o H a b) :
    RadialLe Q e o l b := by
  refine thermal_band_induct left (fun h x _ => ∀ a b, RadialBand Q e o h a b →
    RadialLe Q e o x b) ?_ ?_ a b right
  · intro h q r l' u' cell low _ a' b' band
    obtain ⟨Q',R,next,hi,_⟩ := thermal_band_edges w band
    exact thermal_le_trans w low
      (thermal_le_trans w (thermal_le_same w (thermal_cell_same w cell next).1) hi)
  intro h k x y z c d i j p ih q ik hk yc _ m n band
  obtain ⟨_,_,⟨X',_,hx,_⟩,_⟩ := thermal_band_edges w p
  obtain ⟨_,_,⟨Y',_,ky,_⟩,_⟩ := thermal_band_edges w q
  obtain ⟨_,_,_,_,one,two,_,bd⟩ := thermal_band_cut w band ⟨X',hx⟩ ⟨Y',ky⟩ hk
  exact thermal_le_add w (ih _ _ one) (ik _ _ two) yc bd

#print axioms thermal_band_cut
#print axioms thermal_band_add
#print axioms thermal_band_overlap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
