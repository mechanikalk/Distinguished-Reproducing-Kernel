import ParticleSquareRay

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

/-- A centered section with a compact square has a linear reading
    on every ray. No single-order hypothesis is used. -/
theorem particle_square_linear (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (square : SectionProduct Q e o F' F' G')
    (blank : F' o o) : SectionPower Q e o F' e := by
  obtain ⟨q,go⟩ := (particle_span w kc two three sg o).1
  have go' := particle_section_rows w kc sg go ((am_zero w (square o o o q blank blank go)).mpr (.inl am_refl))
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨_,_,_,_,_,sb,sc,sd,_,_,_,_,take,_⟩ := particle_components w kc two three sf hi
  intro s x y z sx fx
  obtain ⟨a,b,c,d,ray⟩ := (particle_span w kc two three sf x).2
  obtain ⟨A,B,C,D,sq⟩ := (particle_span w kc two three sg x).2
  obtain ⟨_,xb,xc,xd⟩ := take _ _ _ _ _ ray
  have law : RayLaw Q e o F' x o b c d :=
    fun _ _ _ h v => particle_ray_rows w (ray _ _ _ h v)
      ⟨particle_square_blank w ray blank,am_refl,am_refl,am_refl⟩
  have out : RayLaw Q e o G' x o B C D :=
    fun _ _ _ h v => particle_ray_rows w (sq _ _ _ h v)
      ⟨particle_square_blank w sq go',am_refl,am_refl,am_refl⟩
  obtain ⟨co,doo⟩ := particle_square_ray w kc two three sf sg square law out
    (particle_section_aligned w kc sb xb) (particle_section_aligned w kc sc xc)
    (particle_section_aligned w kc sd xd)
  have linear : ∀ u v l, am_mul Q e o u x v → F' v l → am_mul Q e o u b l := by
    intro u v l uv vl
    obtain ⟨_,_,_,_,_,_,_,mc,md,op,bh,un,gl⟩ := law u v l uv vl
    have gz := am_rev ((rc_add_zero w ((am_zero w mc).mpr (.inr co))).mp op)
    have bn := (rc_add_zero w ((am_zero w md).mpr (.inr doo))).mp bh
    exact am_move w un am_refl (am_rev bn) ((rc_add_zero w gz).mp (an_swap w gl))
  obtain ⟨v,fy⟩ := (particle_span w kc two three sf y).1
  have bz : SameRow Q b z := am_congr w am_one_left (linear e x z am_one_left fx) am_refl am_refl
  exact ⟨s,v,rpow_one w (ad_axis w sx),am_move w (linear s y v sx fy) am_refl bz am_refl,fy⟩

#print axioms particle_square_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
