import ParticlePairPhase
import ParticlePairTwice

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

/-- Evaluate the partners for J, hJ and h²J where h² is the
    quarter-turn. If two reference lines cover the three readings,
    either a half-step or the full turn has a scalar response. -/
theorem particle_pair_three (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (cover : TwoPartnerLines Q e o K L H') (turn : Turn Q e o i) :
    ∃ b, SectionGain Q e o H' i b := by
  obtain ⟨A',B',sa,sb,read⟩ := cover
  obtain ⟨h,unit,hh⟩ := particle_pair_step w turn
  obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w turn)
  have whole : NormAt Q e o i e := ⟨j,ij,(turn_star w turn ij).2⟩
  obtain ⟨R',rev,cells⟩ := particle_reverse_exists w kc lp
  obtain ⟨U',mid,both,one⟩ := particle_reverse_phase w kc lp rev cells unit
  obtain ⟨V',endRev,final,next⟩ := particle_reverse_phase w kc lp mid both unit
  have chain := particle_pair_chain w hh one next
  obtain ⟨S',ss,hs,first⟩ := read R' rev cells
  obtain ⟨T',st,ht,second⟩ := read U' mid both
  obtain ⟨Z',sz,hz,third⟩ := read V' endRev final
  have lift := particle_pair_twice w hh live
  rcases first with a|b
  · rcases second with a'|b'
    · exact lift (particle_pair_coincide w kc lp two three sh live rev unit one ss hs st ht sa a a')
    rcases third with a''|b''
    · exact particle_pair_coincide w kc lp two three sh live rev whole chain ss hs sz hz sa a a''
    exact lift (particle_pair_coincide w kc lp two three sh live mid unit next st ht sz hz sb b' b'')
  rcases second with a'|b'
  · rcases third with a''|b''
    · exact lift (particle_pair_coincide w kc lp two three sh live mid unit next st ht sz hz sa a' a'')
    exact particle_pair_coincide w kc lp two three sh live rev whole chain ss hs sz hz sb b b''
  exact lift (particle_pair_coincide w kc lp two three sh live rev unit one ss hs st ht sb b b')

#print axioms particle_pair_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
