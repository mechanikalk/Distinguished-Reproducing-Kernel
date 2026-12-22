import ParticleExchangeSpectrum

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

/-- On the entire measured space, including the blank profile,
    an exchange output exists and is uniquely the output of
    the measured flux in the corresponding coordinates. -/
theorem particle_all_reports (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) :
    ∀ I J N W, Aligned Q e I → Aligned Q e J → Aligned Q e N → Aligned Q e W →
      ∃ a b c d A E F G i j n m,
        Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧
        DegreeCoordinates Q e o h p a b c d I J N W ∧
        FluxAction Q e o e g r t k a b c d A E F G ∧
        DegreeCoordinates Q e o h p A E F G i j n m ∧
        ExchangeAction Q e o U t U k k t I J N W i j n m ∧
        (∀ x y z v, ExchangeAction Q e o U t U k k t I J N W x y z v ↔
          SameRow Q x i ∧ SameRow Q y j ∧ SameRow Q z n ∧ SameRow Q v m) ∧
        ∀ l, ExchangeMode Q e o K U t U k k t l I J N W ↔ RadialMode Q e o K e g r t k l a b c d := by
  intro I J N W ri rj rn rw
  have rh := ad_axis w (am_reverse w third)
  have rp := an_sum_axis w rh rh twice
  have rg := az_diff_axis w am_unit (am_null w) neg
  have nh := fun eq => am_one_live w ((am_zero w third).mpr (.inr eq))
  obtain ⟨a,b,c,d,ra,rb,rc,rd,input⟩ := particle_coordinates_back w rh rp nh ri rj rn rw
  obtain ⟨A,E,F,G,flow,rA,rE,rF,rG,_⟩ := particle_action w two three four am_unit rg ra rb rc rd
  obtain ⟨i,j,n,m,_,_,_,_,out⟩ := particle_coordinates w rh rp rA rE rF rG
  exact ⟨a,b,c,d,A,E,F,G,i,j,n,m,ra,rb,rc,rd,input,flow,out,
    particle_intertwine w two three four third twice neg rt input flow out,
    fun _ _ _ _ => particle_exchange_output w two three four third twice neg rt ri rj rn rw input flow out,
    fun _ => particle_exchange_mode w kc lp two three four third twice neg rt ra rb rc rd ri rj rn rw input⟩

#print axioms particle_all_reports
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
