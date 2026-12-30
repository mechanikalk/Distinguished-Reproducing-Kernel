import ParticlePairScale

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

/-- When two partners agree up to scale, evaluate both at the
    same point. The phase on the second reversal cancels the
    conjugate phase of the moved input. -/
theorem particle_pair_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (rev : ReverseReading K L R') (unit : NormAt Q e o h e)
    (rotate : ∀ x y, Z' x y ↔ ∃ z, R' x z ∧ am_mul Q e o h z y)
    (ss : SectionSpan Q e o (fun _ => True) K S') (hs : PartnerRead Q e o R' H' S')
    (st : SectionSpan Q e o (fun _ => True) K T') (ht : PartnerRead Q e o Z' H' T')
    (ratio : SectionRatio Q e o S' T' a) : ∃ b, SectionGain Q e o H' h b := by
  obtain ⟨l,hl,one⟩ := unit
  obtain ⟨m,sm⟩ := (particle_span w kc two three ss e).1
  obtain ⟨n,tn⟩ := (particle_span w kc two three st e).1
  obtain ⟨b,rb,ab,_⟩ := am_star_total w (ad_axis w (ratio e m n sm tn))
  refine ⟨b,?_⟩
  intro x y p xy hx
  obtain ⟨u,xu⟩ := rev.1 x
  obtain ⟨v,yv⟩ := rev.1 y
  have lv := (particle_reverse_linear w kc lp rev).2 xu yv hl xy
  have vu := particle_reassociate w one lv am_one_left
  have yu := (rotate y u).mpr ⟨v,yv,vu⟩
  obtain ⟨q,hy⟩ := (particle_span w kc two three sh y).1
  obtain ⟨d,su⟩ := (particle_span w kc two three ss u).1
  obtain ⟨g,tu⟩ := (particle_span w kc two three st u).1
  obtain ⟨c,bc,_⟩ := am_total w rb p
  have gc := ac_star_product w ab (am_star_rev w (hs x u p d xu hx su)) (ratio u d g su tu) bc
  have cq := am_star_congr w gc (am_star_rev w (ht y u q g yu hy tu)) am_refl
  exact ⟨q,am_move w bc am_refl am_refl cq,hy⟩

theorem particle_pair_coincide (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (rev : ReverseReading K L R') (unit : NormAt Q e o h e)
    (rotate : ∀ x y, Z' x y ↔ ∃ z, R' x z ∧ am_mul Q e o h z y)
    (ss : SectionSpan Q e o (fun _ => True) K S') (hs : PartnerRead Q e o R' H' S')
    (st : SectionSpan Q e o (fun _ => True) K T') (ht : PartnerRead Q e o Z' H' T')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (left : ∃ a, SectionRatio Q e o A' S' a) (right : ∃ b, SectionRatio Q e o A' T' b) :
    ∃ b, SectionGain Q e o H' h b := by
  have ls := particle_partner_live w kc two three rev.1 ss hs live
  obtain ⟨_,ratio⟩ := particle_pair_scale w kc two three sa st ls left right
  exact particle_pair_phase w kc lp two three sh rev unit rotate ss hs st ht ratio

#print axioms particle_pair_phase
#print axioms particle_pair_coincide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
