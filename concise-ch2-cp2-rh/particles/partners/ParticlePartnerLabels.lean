import ParticlePartnerSpan
import ParticlePartnerTransport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop} {R' F' G' : X → X → Prop}
variable {e o f u v : X}

/-- The partner of a primitive section is read at the reversed label.
    For the converse the reversed images of the two frame points separate
    labels, even before any test of the unit cells. -/
theorem particle_partner_labels (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L R')
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a) :
    PartnerRead Q e o R' F' G' ↔ ∃ y, R' u y ∧ SameRow Q y v := by
  have flip : ∀ {x y p q}, R' x p → R' y q → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o q p a :=
    (particle_reverse_pair w kc lp rev.1).mp rev
  constructor
  · intro partner
    obtain ⟨t,ut⟩ := rev.1 u
    obtain ⟨p,ep⟩ := rev.1 e
    obtain ⟨q,fq⟩ := rev.1 f
    have source := particle_primitive_basis w
    have target : PlaneFrame Q e o e p q :=
      ⟨source.1,(flip ep ep e).mp source.2.1,(flip fq fq e).mp source.2.2.1,
        (flip fq ep o).mp (ap_swap w source.2.2.2 am_star_zero)⟩
    have compare : ∀ x y, R' x y → ∃ a, ap_value Q e o t y a ∧ ap_value Q e o v y a := by
      intro x y xy
      obtain ⟨a,xu,_⟩ := ap_total w x u
      obtain ⟨b,yv,_⟩ := ap_total w y v
      have ab := partner x y a b xy ((first x a).mpr xu) ((second y b).mpr yv)
      exact ⟨a,(flip xy ut a).mp xu,ap_swap w yv (am_star_rev w ab)⟩
    obtain ⟨_,tp,vp⟩ := compare e p ep
    obtain ⟨_,tq,vq⟩ := compare f q fq
    exact ⟨t,ut,frame_separates w target tp vp tq vq⟩
  rintro ⟨t,ut,tv⟩ x y a b xy fa gb
  have ty := (flip xy ut a).mp ((first x a).mp fa)
  exact aq_star w (ap_compat w ty tv am_refl am_refl) ((second y b).mp gb)

/-- Resolving the whole pairing is equivalent to taking a unit label
    and a partner in the compact span under one reversal with both unit
    cells. Uniqueness recovers the second label from its section. -/
theorem particle_partner_resolution (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    PairResolution Q e o F' G' ↔
      (∃ u, ap_value Q e o u u e ∧ ∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
      SectionSpan Q e o (fun _ => True) K G' ∧
      ∃ R', ReverseReading K L R' ∧ (∀ x y, R' x y → K x y e ∧ L x y e) ∧
        PartnerRead Q e o R' F' G' := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨_,three⟩ := add r e
  constructor
  · intro pair
    obtain ⟨u,v,basis,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
    obtain ⟨R,rev,cells,uv⟩ := (particle_reverse_all w kc lp basis.2.1).mp basis
    have sg := ((particle_primitive_label w kc two three (F':=G')).mpr ⟨v,second⟩).1
    exact ⟨⟨u,basis.2.1,first⟩,sg,R,rev,cells,
      (particle_partner_labels w kc lp rev first second).mpr ⟨v,uv,am_refl⟩⟩
  rintro ⟨⟨u,uu,first⟩,sg,R,rev,cells,fg⟩
  obtain ⟨v,uv⟩ := rev.1 u
  let H := fun x a => ap_value Q e o x v a
  have second : ∀ x a, H x a ↔ ap_value Q e o x v a := fun _ _ => Iff.rfl
  have sf := ((particle_primitive_label w kc two three (F':=F')).mpr ⟨u,first⟩).1
  have sh := ((particle_primitive_label w kc two three (F':=H)).mpr ⟨v,second⟩).1
  have fh := (particle_partner_labels w kc lp rev first second).mpr ⟨v,uv,am_refl⟩
  have label := particle_partner_unique w kc lp two three rev cells sf sg sh fg fh
  exact particle_frame_resolves w ⟨u,v,particle_reverse_frame w kc lp rev cells uu uv,first,label⟩

#print axioms particle_partner_labels
#print axioms particle_partner_resolution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
