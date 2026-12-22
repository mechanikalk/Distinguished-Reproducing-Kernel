import ParticleDiagonalRead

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
variable {K₁ : X}

/-- In one coordinate the same two mixed pairings give the excess
    at the sum and the deficit at the difference. -/
theorem particle_diagonal_even_axis (w : rw_marked Q e o f M D₀ P)
    (hk : IntrinsicSum Q h k o) (ah : IntrinsicSum Q a h x) (ak : IntrinsicSum Q a k y)
    (na : NormAt Q e o a u) (nh : NormAt Q e o h v)
    (nx : NormAt Q e o x n) (ny : NormAt Q e o y m) (sum : IntrinsicSum Q u v p) :
    ∃ c, IntrinsicSum Q p c n ∧ IntrinsicSum Q c m p := by
  have add := (an_group w).reversible.toProbeSum.total
  have aa := norm_pair_axis w na
  have hh := norm_pair_axis w nh
  obtain ⟨i,ai,_⟩ := ap_total w a h
  obtain ⟨j,hj,_⟩ := ap_total w h a
  obtain ⟨c,ij⟩ := add i j
  have hy := an_swap w (ro_back w ak (an_swap w hk))
  refine ⟨c,?_,plane_gap w aa hh hy (norm_pair_axis w ny) ai hj sum ij⟩
  obtain ⟨r,ui⟩ := add u i
  obtain ⟨s,vj⟩ := add v j
  obtain ⟨_,rs⟩ := add r s
  have xx := ap_add w (ah_add_right w aa ai ah ui)
    (ah_add_right w hj hh ah (an_swap w vj)) ah rs
  exact raq_medial w ui vj sum ij
    ((ag_rows w am_refl am_refl (ap_unique w xx (norm_pair_axis w nx))).mp rs)

/-- Adding the two opposite joint readings cancels the mixed
    pairings in both coordinates, including at zero. -/
theorem particle_diagonal_even (w : rw_marked Q e o f M D₀ P)
    (hk : IntrinsicSum Q h k o) (HK : IntrinsicSum Q H K₁ o)
    (ah : IntrinsicSum Q a h x) (ak : IntrinsicSum Q a k y)
    (bH : IntrinsicSum Q b H X₁) (bK : IntrinsicSum Q b K₁ X₂)
    (ab : JointNorm Q e o a b u) (hH : JointNorm Q e o h H v)
    (plus : JointNorm Q e o x X₁ n) (minus : JointNorm Q e o y X₂ m)
    (sum : IntrinsicSum Q u v p) (dbl : IntrinsicSum Q p p q) :
    IntrinsicSum Q n m q := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨A,B,na,nb,AB⟩ := ab
  obtain ⟨C,D,nh,nH,CD⟩ := hH
  obtain ⟨_,_,nx,nX,xx⟩ := plus
  obtain ⟨_,_,ny,nY,yy⟩ := minus
  obtain ⟨s,AC⟩ := add A C
  obtain ⟨t,BD⟩ := add B D
  have st := raq_medial w AB CD AC BD sum
  obtain ⟨i,si,iy⟩ := particle_diagonal_even_axis w hk ah ak na nh nx ny AC
  obtain ⟨j,tj,jY⟩ := particle_diagonal_even_axis w HK bH bK nb nH nX nY BD
  obtain ⟨_,ij⟩ := add i j
  exact defect_assoc w (raq_medial w si tj st ij xx) (raq_medial w iy jY ij yy st) dbl

/-- Equal readings at opposite displacements determine the sum of
    the joint norms of the center and the displacement. -/
theorem particle_diagonal_balance (w : rw_marked Q e o f M D₀ P)
    (hk : IntrinsicSum Q h k o) (HK : IntrinsicSum Q H K₁ o)
    (ah : IntrinsicSum Q a h x) (ak : IntrinsicSum Q a k y)
    (bH : IntrinsicSum Q b H X₁) (bK : IntrinsicSum Q b K₁ X₂)
    (ab : JointNorm Q e o a b u) (hH : JointNorm Q e o h H v)
    (plus : JointNorm Q e o x X₁ n) (minus : JointNorm Q e o y X₂ n) :
    IntrinsicSum Q u v n := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,sum⟩ := add u v
  obtain ⟨_,dbl⟩ := add p p
  have nn := particle_diagonal_even w hk HK ah ak bH bK ab hH plus minus sum dbl
  exact (ag_rows w am_refl am_refl (ri_half_unique w dbl nn am_refl)).mp sum

#print axioms particle_diagonal_even_axis
#print axioms particle_diagonal_even
#print axioms particle_diagonal_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
