import ParticlePairReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- For opposite readings g + k and g + l, the even part of their
    pointwise squares is g² + k². Neither input needs to be live. -/
theorem particle_square_even (w : rw_marked Q e o f M D₀ P)
    (nk : IntrinsicSum Q k l o) (gz : IntrinsicSum Q g k z) (gy : IntrinsicSum Q g l y)
    (nm : IntrinsicSum Q m n o) (gz' : IntrinsicSum Q G m Z) (gy' : IntrinsicSum Q G n Y)
    (zz : am_mul Q e o z z Z) (yy : am_mul Q e o y y Y)
    (gg : am_mul Q e o g g a) (kk : am_mul Q e o k k b) : IntrinsicSum Q a b G := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have rg := ad_axis w gg
  have rk := ad_axis w kk
  have rl := az_diff_axis w rk (am_null w) nk
  obtain ⟨d,gd⟩ := add g g
  obtain ⟨h,kh⟩ := add k k
  have zy := raq_medial w gd nk gz gy (zero d).2
  have yh := az_rotate w (ro_back w gy (an_swap w nk)) kh gz
  -- Group Z + Y as g(z + y) + k(z - y).
  obtain ⟨_,gZ,_⟩ := am_total w rg z
  obtain ⟨_,gY,_⟩ := am_total w rg y
  obtain ⟨_,kZ,_⟩ := am_total w rk z
  obtain ⟨_,kY,_⟩ := am_total w rk y
  obtain ⟨_,lY,_⟩ := am_total w rl y
  obtain ⟨_,gD,_⟩ := am_total w rg d
  obtain ⟨_,kH,_⟩ := am_total w rk h
  have left := ag_distrib w zy gZ gY gD
  have right := ro_back w (an_swap w (ag_distrib w yh kY kH kZ))
    (ad_right w law nk kY lY am_zero_left)
  obtain ⟨q,dbl⟩ := add G G
  have total := raq_medial w dbl nm gz' gy' (zero q).2
  have grouped := raq_medial w (ad_right w law gz gZ kZ zz)
    (ad_right w law gy gY lY yy) left right total
  obtain ⟨s,ab⟩ := add a b
  have ss := raq_medial w (ag_distrib w gd gg gg gD) (ag_distrib w kh kk kk kH) ab ab grouped
  exact (ag_rows w am_refl am_refl (ri_half_unique w ss dbl am_refl)).mp ab

#print axioms particle_square_even
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
