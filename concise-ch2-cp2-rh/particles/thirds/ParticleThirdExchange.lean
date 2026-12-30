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

/-- An independent reading of the same negative fraction. The first
    radial exchange equation fixes the second coefficient on order two.
    This proof has no motion pair and uses no trace observable. -/
theorem particle_third_exchange (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o)
    (td : am_mul Q e o t d e) (dd : IntrinsicSum Q d d p) (tn : am_mul Q e o t n g) :
    ∃ k U l, IntrinsicSum Q t e k ∧ am_mul Q e o r t U ∧ ZLabel Q e o r l ∧
      (∃ I J N W, SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W ∧ SameRow Q J n) ∧
      ∀ z A E F G, SameRow Q A e → ExchangeMode Q e o K U t U k k t z A E F G →
        (SameRow Q z l ↔ SameRow Q E n) := by
  have law := an_group w
  have rt := ad_axis w td
  have rr := an_sum_axis w am_unit am_unit two
  obtain ⟨U,ru,_⟩ := am_total w rr t
  obtain ⟨l,rk,_⟩ := am_total w rr k
  have label : ZLabel Q e o r l := ⟨t,k,three,four,rk⟩
  have ord := (particle_spectrum w kc two three (j:=r)).mpr (.inr (.inr (.inl am_refl)))
  obtain ⟨I,J,N,W,ie,mode⟩ :=
    (particle_exchange_spectrum w kc lp two three four td dd neg ru).2.mpr ⟨r,ord,label⟩
  obtain ⟨b,c,a,rad,_,u,_,_,_,_,db,_,_,eu,_⟩ :=
    particle_exchange_normal w kc lp two three four td dd neg ru ie mode
  obtain ⟨i,s,m,h,v,_,ei,eb,oe,sh,ih,le⟩ :=
    (particle_mode_chain w kc lp two three four td dd am_refl neg rad).1.1
  have rl := am_closed w rk (an_sum_axis w rt am_unit four)
  have vl := am_congr w le (am_one_right w rl) am_refl am_refl
  have rh := am_move w ih (law.single ei two) am_refl vl
  have hk := (am_cancel w (ri_two_live w two) rh rk).mpr am_refl
  have bk := (ag_rows w (am_congr w eb am_one_left am_refl am_refl) hk
    (am_congr w oe am_zero_left am_refl am_refl)).mp sh
  obtain ⟨y,tu,_⟩ := am_total w rt u
  have tb := am_move w tu am_refl am_refl
    (am_congr w (am_compose w td db tu) am_one_left am_refl am_refl)
  obtain ⟨z,tj,_⟩ := am_total w rt J
  have tz := ag_distrib w eu (am_one_right w rt) tb tj
  have zg := an_unique w (az_rotate w (an_swap w four) tz (an_swap w bk)) neg
  have jn := (am_cancel w (roc_live w (rc_succ (count_one w) two) three) tj tn).mpr zg
  refine ⟨k,U,l,four,ru,label,⟨I,J,N,W,ie,mode,jn⟩,?_⟩
  intro v A E F G ae other
  have eq := (particle_exchange_separate w kc lp two three four td dd neg ru ae ie other mode).1
  exact ⟨fun vl => am_trans (eq.mp vl) jn,fun en => eq.mpr (am_trans en (am_rev jn))⟩

#print axioms particle_third_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
