import ParticleDiagonalRay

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

theorem particle_diagonal_center (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G') :
    F' o o ∧ G' o o := by
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf o).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three sg o).1
  obtain ⟨_,ab,oo⟩ := diag o a b fa gb
  obtain ⟨ao,bo⟩ := particle_diagonal_zero w ab (ap_unique w oo (ap_zero w o))
  exact ⟨particle_section_rows w kc sf fa ao,particle_section_rows w kc sg gb bo⟩

theorem particle_diagonal_coeff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F') (blank : F' o o) (x : X) :
    ∃ b c d, RayLaw Q e o F' x o b c d ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨_,_,_,_,_,sb,sc,sd,_,_,_,_,take,_⟩ := particle_components w kc two three sf hi
  obtain ⟨a,b,c,d,ray⟩ := (particle_span w kc two three sf x).2
  obtain ⟨_,xb,xc,xd⟩ := take _ _ _ _ _ ray
  refine ⟨b,c,d,?_,particle_section_aligned w kc sb xb,particle_section_aligned w kc sc xc,
    particle_section_aligned w kc sd xd⟩
  intro s y z sy fy
  exact particle_ray_rows w (ray s y z sy fy)
    ⟨particle_square_blank w ray blank,am_refl,am_refl,am_refl⟩

theorem particle_diagonal_read (w : rw_marked Q e o f M D₀ P)
    (law : RayLaw Q e o F' x o b c d) (co : SameRow Q c o) (doo : SameRow Q d o)
    (sx : am_mul Q e o s x y) (fz : F' y z) : am_mul Q e o s b z := by
  obtain ⟨_,_,_,_,_,_,_,mc,md,op,bh,un,gl⟩ := law s y z sx fz
  have gz := am_rev ((rc_add_zero w ((am_zero w mc).mpr (.inr co))).mp op)
  have bn := (rc_add_zero w ((am_zero w md).mpr (.inr doo))).mp bh
  exact am_move w un am_refl (am_rev bn) ((rc_add_zero w gz).mp (an_swap w gl))

/-- The diagonal forces a first-order response without prescribing
    either a partner or the existence of products of sections. -/
theorem particle_diagonal_linear (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G') :
    PowerSpace Q e o K e F' := by
  obtain ⟨fo,go⟩ := particle_diagonal_center w kc two three sf sg diag
  refine ⟨sf,?_⟩
  intro s x y z sx fx
  obtain ⟨b,c,d,law,rb,rc,rd⟩ := particle_diagonal_coeff w kc two three sf fo x
  obtain ⟨B,C,D,other,rB,rC,rD⟩ := particle_diagonal_coeff w kc two three sg go x
  obtain ⟨_,jb⟩ := particle_diagonal_total w rb rB
  obtain ⟨_,jc⟩ := particle_diagonal_total w rc rC
  obtain ⟨_,jd⟩ := particle_diagonal_total w rd rD
  obtain ⟨_,xx,_⟩ := ap_total w x x
  obtain ⟨co,_,doo,_⟩ := particle_diagonal_ray w kc two three sf sg diag law other xx jb jc jd
  have bz : SameRow Q b z := am_congr w am_one_left
    (particle_diagonal_read w law co doo am_one_left fx) am_refl am_refl
  obtain ⟨v,fy⟩ := (particle_span w kc two three sf y).1
  exact ⟨s,v,rpow_one w (ad_axis w sx),
    am_move w (particle_diagonal_read w law co doo sx fy) am_refl bz am_refl,fy⟩

#print axioms particle_diagonal_center
#print axioms particle_diagonal_coeff
#print axioms particle_diagonal_read
#print axioms particle_diagonal_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
