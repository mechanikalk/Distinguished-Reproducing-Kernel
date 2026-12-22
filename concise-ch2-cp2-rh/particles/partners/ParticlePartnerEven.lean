import ParticlePartnerSpan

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
variable {e o f r t i j : X}

/-- Two sections that return to one another give a live section
    returning to itself at the same order. If their sum vanishes
    at a live point, turning the two summands in opposite directions
    gives a nonblank reading at that same point. -/
theorem particle_partner_even (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (rt : Turn Q e o i)
    (sf : PowerSpace Q e o K j F') (sg : PowerSpace Q e o K j G')
    (fg : PartnerRead Q e o R' F' G') (gf : PartnerRead Q e o R' G' F')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) :
    ∃ U', PowerSpace Q e o K j U' ∧ (∃ x z, U' x z ∧ ¬ SameRow Q z o) ∧
      PartnerRead Q e o R' U' U' := by
  obtain ⟨scale,add⟩ := (particle_power_space w kc lp j).2.1
  obtain ⟨x,a,fa,na⟩ := live
  obtain ⟨b,gb⟩ := (particle_span w kc two three sg.1 x).1
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,ab⟩ := sum a b
  rcases ro_cases w c with blank | nz
  · have ri := turn_axis w rt
    obtain ⟨p,rp,star,back,_⟩ := am_star_total w ri
    obtain ⟨ip,unit⟩ := turn_star w rt star
    have np : ¬ SameRow Q p o := fun po => am_one_live w ((am_zero w unit).mpr (.inr po))
    obtain ⟨u,ia,_⟩ := am_total w ri a
    obtain ⟨v,pb,_⟩ := am_total w rp b
    obtain ⟨d,uv⟩ := sum u v
    have nd : ¬ SameRow Q d o := by
      intro dz
      obtain ⟨l,pa,_⟩ := am_total w rp a
      have ul := ad_right w (an_group w) ip ia pa am_zero_left
      have lv := an_unique w ul ((ag_rows w am_refl am_refl dz).mp uv)
      exact na ((an_fixed w ((ag_rows w am_refl am_refl blank).mp ab)).mp
        ((am_cancel w np pa pb).mpr lv))
    refine ⟨_,add _ _ (scale i F' ri sf) (scale p G' rp sg),
      ⟨x,d,⟨u,v,⟨a,fa,ia⟩,⟨b,gb,pb⟩,uv⟩,nd⟩,?_⟩
    rintro y z s w' yz ⟨m,n,⟨h,fh,ih⟩,⟨k,gk,pk⟩,mn⟩ ⟨q,r',⟨l,fl,il⟩,⟨j',gj,pj⟩,qr⟩
    exact ap_star_add w (ac_star_product w star (fg y z h j' yz fh gj) ih pj)
      (ac_star_product w back (gf y z k l yz gk fl) pk il) mn (an_swap w qr)
  refine ⟨_,add F' G' sf sg,⟨x,c,⟨a,b,fa,gb,ab⟩,nz⟩,?_⟩
  rintro y z s w' yz ⟨m,n,fm,gn,mn⟩ ⟨q,r',fq,gr,qr⟩
  exact ap_star_add w (fg y z m r' yz fm gr) (gf y z n q yz gn fq) mn (an_swap w qr)

#print axioms particle_partner_even

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
