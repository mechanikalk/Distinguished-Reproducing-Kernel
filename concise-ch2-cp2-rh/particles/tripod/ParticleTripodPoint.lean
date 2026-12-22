import ParticleTripodRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Pass from the two frame readings to the quadratic block. -/
theorem particle_tripod_block (w : rw_marked Q e o f M D₀ P)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (aa : am_mul Q e o a a i) (ab : am_mul Q e o a b j) (bb : am_mul Q e o b b k) :
    BlockTwo Q e o f x i j k o := by
  obtain ⟨_,_,ru,_,_,vf,sum⟩ := particle_frame_at w x
  obtain ⟨xu,xv⟩ := ap_coordinates w sum vf ru
  have ua := ap_unique w xu xa
  have vb := ap_unique w xv xb
  obtain ⟨_,ai,_⟩ := am_total w xa.1 i
  obtain ⟨_,bi,_⟩ := am_total w xb.1 i
  obtain ⟨_,ak,_⟩ := am_total w xa.1 k
  obtain ⟨_,bk,_⟩ := am_total w xb.1 k
  exact ⟨a,b,_,_,_,_,⟨xa.1,xb.1,_,am_move w vf vb am_refl am_refl,
    (ag_rows w ua am_refl am_refl).mp sum⟩,⟨aa,ab,bb,ai,bi,ak,bk⟩,am_refl⟩

theorem particle_tripod_point (w : rw_marked Q e o f M D₀ P) (x : X) :
    ∃ a b i j k, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      am_mul Q e o a a i ∧ am_mul Q e o a b j ∧ am_mul Q e o b b k ∧ BlockTwo Q e o f x i j k o := by
  obtain ⟨a,b,ra,rb,_,bf,sum⟩ := particle_frame_at w x
  obtain ⟨xe,xf⟩ := ap_coordinates w sum bf ra
  obtain ⟨_,aa,_⟩ := am_total w ra a
  obtain ⟨_,ab,_⟩ := am_total w ra b
  obtain ⟨_,bb,_⟩ := am_total w rb b
  exact ⟨a,b,_,_,_,xe,xf,aa,ab,bb,particle_tripod_block w xe xf aa ab bb⟩

theorem particle_tripod_equal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (same : ∀ x, ∃ a, H' x a ∧ I' x a) : Equivalent H' I' := by
  intro x z
  obtain ⟨_,ha,ia⟩ := same x
  exact ⟨fun hz => particle_section_rows w kc pi.1 ia
      (particle_section_single w kc two three ph.1 ha hz),
    fun iz => particle_section_rows w kc ph.1 ha
      (particle_section_single w kc two three pi.1 ia iz)⟩

#print axioms particle_tripod_block
#print axioms particle_tripod_point
#print axioms particle_tripod_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
