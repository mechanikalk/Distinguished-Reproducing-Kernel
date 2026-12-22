import ParticleSquareEven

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

/-- The blank reading of F at zero eliminates the constant
    coefficient on every ray, including a blank ray. -/
theorem particle_square_blank (w : rw_marked Q e o f M D₀ P)
    (law : RayLaw Q e o F' x a b c d) (blank : F' o o) : SameRow Q a o := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact particle_ray_same w (s := o) (a := a) (b := b) (c := c) (d := d)
    ⟨o,o,o,a,b,o,am_zero_left,am_zero_left,am_zero_left,(zero a).2,(zero b).2,
      am_zero_left,(zero a).2⟩ (law o o o am_zero_left blank)

/-- Compare the even parts of the squared readings and the
    proposed compact section at two opposite displacements. -/
theorem particle_square_sample (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (square : SectionProduct Q e o F' F' G')
    (law : RayLaw Q e o F' x o b c d) (out : RayLaw Q e o G' x o B C D)
    (st : IntrinsicSum Q s p o) (ss : am_mul Q e o s s u) :
    ∃ g v h k W, am_mul Q e o u c g ∧ am_mul Q e o u d v ∧
      IntrinsicSum Q b v h ∧ am_mul Q e o s h k ∧ am_mul Q e o u C W ∧
      ∀ a l, am_mul Q e o g g a → am_mul Q e o k k l → IntrinsicSum Q a l W := by
  have rp := az_diff_axis w (ad_axis w ss) (am_null w) st
  obtain ⟨i,sx,_⟩ := am_total w (ad_axis w ss) x
  obtain ⟨j,px,_⟩ := am_total w rp x
  obtain ⟨z,iz⟩ := (particle_span w kc two three sf i).1
  obtain ⟨y,jy⟩ := (particle_span w kc two three sf j).1
  obtain ⟨Z,iZ⟩ := (particle_span w kc two three sg i).1
  obtain ⟨Y,jY⟩ := (particle_span w kc two three sg j).1
  obtain ⟨a,v,g,h,k,l,ua,uv,ag,bv,sk,pl,gk,gl⟩ :=
    particle_ray_factor w st ss (law s i z sx iz) (law p j y px jy)
  obtain ⟨A,_,W,_,_,_,uA,_,AW,_,sm,pn,Wm,Wn⟩ :=
    particle_ray_factor w st ss (out s i Z sx iZ) (out p j Y px jY)
  have ga := (rc_add_zero w am_refl).mp (an_swap w ag)
  have WA := (rc_add_zero w am_refl).mp (an_swap w AW)
  refine ⟨g,v,h,k,W,am_move w ua am_refl am_refl ga,uv,bv,sk,am_move w uA am_refl am_refl WA,?_⟩
  intro a l gg kk
  exact particle_square_even w (ad_right w (an_group w) st sk pl am_zero_left) gk gl
    (ad_right w (an_group w) st sm pn am_zero_left) Wm Wn
    (square _ _ _ _ iz iz iZ) (square _ _ _ _ jy jy jY) gg kk

#print axioms particle_square_blank
#print axioms particle_square_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
