import ParticleSquareExact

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

/-- One unit input measures the full squared norm of the recovered
    label. Both values are read at the same point. The preimage of
    that point under the reversal supplies its perpendicular. -/
theorem particle_square_diagonal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G')
    (label : ∀ y z, F' y z ↔ ap_value Q e o y u z)
    (unit : ap_value Q e o x x e)
    (fa : F' x a) (gb : G' x b) (pa : NormAt Q e o a p)
    (qb : NormAt Q e o b q) (sum : IntrinsicSum Q p q z) : ap_value Q e o u u z := by
  obtain ⟨y,k,yk,kx⟩ := particle_partner_onto w kc lp rev cells x
  have kk := ap_compat w unit (am_rev kx) (am_rev kx) am_refl
  have yy := ((particle_reverse_pair w kc lp rev.1).mp rev yk yk e).mpr kk
  have basis := particle_reverse_frame w kc lp rev cells yy yk
  obtain ⟨d,yd⟩ := (particle_span w kc two three sf y).1
  have db := fg y k d b yk yd (particle_partner_input w kc sg gb (am_rev kx))
  have uy := ap_swap w ((label y d).mp yd) db
  obtain ⟨l,al,pl⟩ := pa
  obtain ⟨m,bm,qm⟩ := qb
  have uk := ap_swap w ((label k a).mp (particle_partner_input w kc sf fa (am_rev kx))) al
  have frame := particle_frame_restore w basis uy uk
  exact particle_frame_comparison w basis frame frame bm (am_star_rev w al)
    qm (aq_comm w pl (am_star_axis w (am_star_rev w al))) (an_swap w sum)

/-- For an actual pair of partners, the complete two-input
    reconstruction can be tested by a square and one diagonal
    comparison after checking the origin. -/
theorem particle_square_resolution (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G')
    (unit : ap_value Q e o x x e) :
    PairResolution Q e o F' G' ↔
      (F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
      (∃ a b p q, F' x a ∧ G' x b ∧ NormAt Q e o a p ∧ NormAt Q e o b q ∧ IntrinsicSum Q p q e) := by
  constructor
  · intro pair
    obtain ⟨⟨u,_,label⟩,_⟩ := (particle_partner_resolution w kc lp).mp pair
    have ph := (particle_primitive_label w kc two three (F':=F')).mpr ⟨u,label⟩
    obtain ⟨a,fa⟩ := pair.1.1 x
    obtain ⟨b,gb⟩ := pair.2.1.1 x
    obtain ⟨i,j,p,q,z,ai,bj,pi,qj,sum,hit⟩ := pair.2.2 x x a b a b fa gb fa gb
    exact ⟨(particle_square_exact w kc two three sf).mpr ph,
      a,b,p,q,fa,gb,⟨i,ai,pi⟩,⟨j,bj,qj⟩,(ag_rows w am_refl am_refl (ap_unique w hit unit)).mp sum⟩
  rintro ⟨sq,a,b,p,q,fa,gb,pa,qb,sum⟩
  obtain ⟨u,label⟩ := (particle_primitive_label w kc two three).mp
    ((particle_square_exact w kc two three sf).mp sq)
  have uu := particle_square_diagonal w kc lp two three rev cells sf sg fg label unit fa gb pa qb sum
  exact (particle_partner_resolution w kc lp).mpr ⟨⟨u,uu,label⟩,sg,R',rev,cells,fg⟩

#print axioms particle_square_diagonal
#print axioms particle_square_resolution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
