import ParticlePartnerSpan
import ParticlePartnerSign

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

theorem particle_partner_input (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sf : SectionSpan Q e o (fun _ => True) K F') (hit : F' x z) (xy : SameRow Q x y) :
    F' y z := by
  obtain ⟨_,_,move⟩ := particle_pull w kc sf am_unit
  exact (move x y z (am_move w am_one_left am_refl am_refl xy)).mp
    ((move x x z am_one_left).mpr hit)

/-- The second reversal reaches the opposite input. Apply that
    fact at the opposite of the desired input. -/
theorem particle_partner_onto (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e) (y : X) :
    ∃ x p, R' x p ∧ SameRow Q p y := by
  obtain ⟨s,ys,_⟩ := (an_group w).inverse y
  obtain ⟨x,sx⟩ := rev.1 s
  obtain ⟨p,xp⟩ := rev.1 x
  exact ⟨x,p,xp,an_unique w ((particle_reverse_square w kc lp rev).mp cells s x p sx xp) (an_swap w ys)⟩

theorem particle_partner_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (fg : PartnerRead Q e o R' F' G') (fh : PartnerRead Q e o R' F' H') :
    ∀ y b, G' y b ↔ H' y b := by
  intro y b
  obtain ⟨x,p,xp,py⟩ := particle_partner_onto w kc lp rev cells y
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf x).1
  obtain ⟨c,gc⟩ := (particle_span w kc two three sg y).1
  obtain ⟨d,hd⟩ := (particle_span w kc two three sh y).1
  have cd := am_star_congr w (fg x p a c xp fa (particle_partner_input w kc sg gc (am_rev py)))
    (fh x p a d xp fa (particle_partner_input w kc sh hd (am_rev py))) am_refl
  exact ⟨fun gb => particle_section_rows w kc sh hd
    (am_trans (am_rev cd) (particle_section_single w kc two three sg gc gb)),
    fun hb => particle_section_rows w kc sg gc
      (am_trans cd (particle_section_single w kc two three sh hd hb))⟩

/-- The adjoint on the output compensates for the adjoint on
    the input. The order of the section is preserved. -/
theorem particle_partner_preserve (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G') : PowerSpace Q e o K j G' := by
  refine ⟨sg,?_⟩
  intro s y t z sy gz
  obtain ⟨x,u,xu,uy⟩ := particle_partner_onto w kc lp rev cells y
  obtain ⟨h,rh,_,hs,_⟩ := am_star_total w (ad_axis w sy)
  obtain ⟨p,hx,_⟩ := am_total w rh x
  obtain ⟨q,pq⟩ := rev.1 p
  have su := (particle_reverse_linear w kc lp rev).2 xu pq hs hx
  have qt := am_congr w su sy am_refl uy
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf.1 x).1
  have az := fg x u a z xu fa (particle_partner_input w kc sg gz (am_rev uy))
  obtain ⟨d,b,hd,da,fb⟩ := sf.2 h x p a hx fa
  obtain ⟨l,rl,sl,_⟩ := rpow_total w (ad_axis w sy) (rpow_count hd)
  have dl := particle_partner_power_star w kc two three order hs hd sl
  obtain ⟨c,lz,_⟩ := am_total w rl z
  obtain ⟨v,gv⟩ := (particle_span w kc two three sg q).1
  have vc := am_star_congr w (fg p q b v pq fb gv) (ac_star_product w dl az da lz) am_refl
  exact ⟨l,c,sl,lz,particle_partner_input w kc sg (particle_section_rows w kc sg gv vc) qt⟩

#print axioms particle_partner_input
#print axioms particle_partner_onto
#print axioms particle_partner_unique
#print axioms particle_partner_preserve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
