import ParticleLinear
import ParticleExpand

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

/-- Test proposed coefficients on every scalar displacement of x. -/
def RayLaw (Q : X → X → Prop) (e o : X) (F' : X → X → Prop) (x a b c d : X) : Prop :=
  ∀ s y z, am_mul Q e o s x y → F' y z → RayValue Q e o s a b c d z

/-- A column is a section on the whole recovered carrier. -/
theorem particle_column (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (y : X) :
    SectionSpan Q e o (fun _ => True) K (fun x z => K x y z) :=
  fun _ col _ _ eq => eq _ _ (col y True.intro)
    (fun _ _ => ⟨fun h => h.2,fun h => ⟨True.intro,h⟩⟩)

/-- Follow the actual pairing at one input through the compact
    cubic on the entire ray, including the origin and zero shifts. -/
theorem particle_column_law (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : ap_value Q e o x y a) (aa : am_mul Q e o a a h)
    (ah : am_mul Q e o a h d) (ta : am_mul Q e o t a b) (th : am_mul Q e o t h c) :
    RayLaw Q e o (fun u z => K u y z) x e b c d := by
  intro s u z sx hit
  obtain ⟨v,diag,cube⟩ := (hs_compact w).mp ((kc _ _ _).mp hit)
  obtain ⟨j,l,uy,jl,el⟩ := (hs_affine w).mp diag
  obtain ⟨_,sa,_⟩ := am_total w (ad_axis w sx) a
  have same := am_trans (ap_unique w (ap_linear w pair sx sa) uy) jl
  exact particle_expand w two three aa ah ta th (am_move w sa am_refl am_refl same) el cube

/-- Column formation, scalar action, addition and equivalent
    readings all preserve the full ray equation. -/
theorem particle_span (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F') (x : X) :
    (∃ z, F' x z) ∧ ∃ a b c d, RayLaw Q e o F' x a b c d := by
  have add := (an_group w).reversible.toProbeSum.total
  refine sec (fun H => (∃ z, H x z) ∧ ∃ a b c d, RayLaw Q e o H x a b c d) ?_ ?_ ?_ ?_
  · intro y _
    obtain ⟨_,hit,_⟩ := (ac_total w x y).1
    obtain ⟨a,pair,_⟩ := ap_total w x y
    obtain ⟨_,other,_⟩ := ap_total w y x
    have ra := am_star_axis w (aq_star w pair other)
    have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
    obtain ⟨h,aa,_⟩ := am_total w ra a
    obtain ⟨_,ah,_⟩ := am_total w ra h
    obtain ⟨_,ta,_⟩ := am_total w rt a
    obtain ⟨_,th,_⟩ := am_total w rt h
    exact ⟨⟨_,True.intro,(kc _ _ _).mpr hit⟩,e,_,_,_,
      fun s u z sx hz => particle_column_law w kc two three pair aa ah ta th s u z sx hz.2⟩
  · rintro l H rl ⟨⟨z,hz⟩,a,b,c,d,law⟩
    obtain ⟨_,lz,_⟩ := am_total w rl z
    obtain ⟨A,la,_⟩ := am_total w rl a
    obtain ⟨B,lb,_⟩ := am_total w rl b
    obtain ⟨C,lc,_⟩ := am_total w rl c
    obtain ⟨D,ld,_⟩ := am_total w rl d
    refine ⟨⟨_,z,hz,lz⟩,A,B,C,D,?_⟩
    rintro s y _ sx ⟨v,hv,lv⟩
    exact particle_ray_scale w (law s y v sx hv) la lb lc ld lv
  · rintro H J ⟨⟨z,hz⟩,a,b,c,d,law⟩ ⟨⟨v,jv⟩,A,B,C,D,law'⟩
    obtain ⟨_,zv⟩ := add z v
    obtain ⟨a₁,aa⟩ := add a A
    obtain ⟨b₁,bb⟩ := add b B
    obtain ⟨c₁,cc⟩ := add c C
    obtain ⟨d₁,dd⟩ := add d D
    refine ⟨⟨_,z,v,hz,jv,zv⟩,a₁,b₁,c₁,d₁,?_⟩
    rintro s y _ sx ⟨i,j,hi,jj,ij⟩
    exact particle_ray_add w (law _ _ _ sx hi) (law' _ _ _ sx jj) aa bb cc dd ij
  rintro H J ⟨⟨z,hz⟩,a,b,c,d,law⟩ eq
  exact ⟨⟨z,(eq x z).mp hz⟩,a,b,c,d,fun s y v sx jv => law s y v sx ((eq y v).mpr jv)⟩

theorem particle_section_single (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F') (fx : F' x y) (gx : F' x z) :
    SameRow Q y z := by
  obtain ⟨_,_,_,_,law⟩ := (particle_span w kc two three sec x).2
  exact particle_ray_same w (law e x y am_one_left fx) (law e x z am_one_left gx)

#print axioms RayLaw
#print axioms particle_column
#print axioms particle_column_law
#print axioms particle_span
#print axioms particle_section_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
