import ParticleJointReturn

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

/-- Compare averaging with the unit difference and the sum over a
    singleton and a repeated reading. The two tests give the same rows. -/
theorem particle_third_balance (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) :
    ∃ d p n, am_mul Q e o t d e ∧ am_mul Q e o t p r ∧ am_mul Q e o t n g ∧
    IntrinsicSum Q d p e ∧ IntrinsicSum Q d n o ∧ ¬ SameRow Q p n ∧
    IntrinsicSum Q e n p ∧ (∃ c, IntrinsicSum Q n n c ∧ IntrinsicSum Q p c o) ∧
    ∀ a b, (IntrinsicSum Q e b a ∧ ∃ c, IntrinsicSum Q b b c ∧ IntrinsicSum Q a c o) ↔
      SameRow Q a p ∧ SameRow Q b n := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have cr := rc_succ (count_one w) two
  have nt := roc_live w cr three
  have rt := am_star_axis w (rc_self w (rc_succ cr three))
  obtain ⟨d,_,_,_,td,_⟩ := am_inverse w rt nt
  obtain ⟨p,dd⟩ := law.reversible.toProbeSum.total d d
  have rd := (ri_double w two).mpr dd
  have tp := raq_cross w rd td (am_one_right w (ad_axis w rd))
  have dp := ad_right w law (an_swap w three) am_one_left rd td
  obtain ⟨n,dn⟩ := law.reversible.onto d o
  obtain ⟨v,tv,_⟩ := am_total w rt n
  have tn := am_move w tv am_refl am_refl
    (an_unique w (ag_distrib w dn td tv (am_zero_right w rt)) neg)
  have gap := an_swap w (az_rotate w (an_swap w dn) dp (zero p).1)
  have diff : ¬ SameRow Q p n :=
    fun eq => am_one_live w (law.cancel (an_swap w gap) (zero n).2 eq)
  have pn := an_swap w (az_rotate w (an_swap w dn) dd (zero d).1)
  obtain ⟨k,nn⟩ := law.reversible.toProbeSum.total n n
  have sum := az_rotate w pn nn dn
  refine ⟨d,p,n,td,tp,tn,dp,dn,diff,gap,⟨k,nn,sum⟩,?_⟩
  intro a b
  constructor
  · rintro ⟨ab,c,bb,ac⟩
    obtain ⟨u,tu,_⟩ := am_total w rt b
    have bc := ad_right w law (an_swap w three) am_one_left ((ri_double w two).mpr bb) tu
    have bn := (am_cancel w nt tu tn).mpr (an_unique w (az_rotate w ab bc ac) neg)
    exact ⟨law.single ((ag_rows w am_refl bn am_refl).mp ab) gap,bn⟩
  rintro ⟨ap,bn⟩
  exact ⟨(ag_rows w am_refl bn ap).mpr gap,k,(ag_rows w bn bn am_refl).mpr nn,
    (ag_rows w ap am_refl am_refl).mpr sum⟩

#print axioms particle_third_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
