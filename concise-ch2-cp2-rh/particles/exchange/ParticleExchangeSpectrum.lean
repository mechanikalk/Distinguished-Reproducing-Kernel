import ParticleExchangeMode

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

/-- An observed unit in the first component gives the unit
    representative in the radial coordinates as well. -/
theorem particle_exchange_normal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (unit : SameRow Q I e) (mode : ExchangeMode Q e o K U t U k k t l I J N W) :
    ∃ b c d, RadialMode Q e o K e g r t k l e b c d ∧
      DegreeCoordinates Q e o h p e b c d I J N W := by
  have rh := ad_axis w (am_reverse w third)
  have rp := an_sum_axis w rh rh twice
  have nh := fun eq => am_one_live w ((am_zero w third).mpr (.inr eq))
  have ri := mode.1
  have rj := mode.2.1
  have rn := mode.2.2.1
  have rw := mode.2.2.2.1
  obtain ⟨a,b,c,d,_,rb,rc,rd,ai,_,_,_,_,_,hb,pb,hc,ax,ay,gy,ab,_,pc,ld⟩ :=
    particle_coordinates_back w rh rp nh ri rj rn rw
  have ae := am_trans ai unit
  have coord : DegreeCoordinates Q e o h p e b c d I J N W :=
    ⟨am_rev unit,_,_,_,_,_,hb,pb,hc,(ag_rows w ae am_refl am_refl).mp ax,
      (ag_rows w ae am_refl am_refl).mp ay,gy,(ag_rows w ae am_refl am_refl).mp ab,_,pc,ld⟩
  exact ⟨b,c,d,(particle_exchange_mode w kc lp two three four third twice neg rt
    am_unit rb rc rd ri rj rn rw coord).mp mode,coord⟩

/-- The second measured coefficient of a normalized mode already
    separates its label. A common label determines all the others. -/
theorem particle_exchange_separate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (unit : SameRow Q I e) (unit' : SameRow Q A e)
    (first : ExchangeMode Q e o K U t U k k t l I J N W)
    (other : ExchangeMode Q e o K U t U k k t z A E F G) :
    (SameRow Q l z ↔ SameRow Q J E) ∧
      (SameRow Q l z → SameRow Q N F ∧ SameRow Q W G) := by
  have rg := az_diff_axis w am_unit (am_null w) neg
  obtain ⟨_,_,_,_,_,unique⟩ := particle_comparison w kc lp two three four third twice am_refl neg am_unit rg
  obtain ⟨b,c,d,one,_,_,_,_,_,_,hb,pb,hc,ax,ay,gy,ab,_,pc,vd⟩ :=
    particle_exchange_normal w kc lp two three four third twice neg rt unit first
  obtain ⟨i,j,n,two',_,_,_,_,_,_,hi,pi,hj,ex,ey,fy,ei,_,qj,wn⟩ :=
    particle_exchange_normal w kc lp two three four third twice neg rt unit' other
  obtain ⟨same,back⟩ := unique _ _ _ _ _ _ _ _ one two'
  have law := an_group w
  have nh := fun eq => am_one_live w ((am_zero w third).mpr (.inr eq))
  have send : ∀ {x y z p q}, SameRow Q x y → IntrinsicSum Q z x p → IntrinsicSum Q z y q →
      SameRow Q p q := fun eq xy yx => law.single ((ag_rows w am_refl eq am_refl).mp xy) yx
  refine ⟨⟨fun eq => send (am_congr w hb hi am_refl (same.mp eq).1) ax ex,
    fun eq => back ((am_cancel w nh hb hi).mpr (law.cancel ax ex eq))⟩,?_⟩
  intro eq
  obtain ⟨bi,cj,dn⟩ := same.mp eq
  have gg := send (am_congr w pb pi am_refl bi) ay ey
  have vv := law.single ((ag_rows w (send bi ab ei) cj am_refl).mp pc) qj
  exact ⟨law.single ((ag_rows w gg (am_congr w hc hj am_refl cj) am_refl).mp gy) fy,
    law.single ((ag_rows w vv dn am_refl).mp vd) wn⟩

/-- Every attained order occurs. Testing every live input yields
    exactly the same range as testing normalized inputs. -/
theorem particle_exchange_spectrum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) :
    ((∃ I J N W, ExchangeMode Q e o K U t U k k t l I J N W) ↔
      ∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l) ∧
    ((∃ I J N W, SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W) ↔
      ∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l) := by
  have rg := az_diff_axis w am_unit (am_null w) neg
  obtain ⟨_,_,any,normal,_⟩ := particle_comparison w kc lp two three four third twice am_refl neg am_unit rg
  obtain ⟨front,back⟩ := particle_change w kc lp two three third twice
  have forward : (∃ I J N W, ExchangeMode Q e o K U t U k k t l I J N W) →
      ∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l := by
    rintro ⟨I,J,N,W,mode⟩
    have ri := mode.1
    have rj := mode.2.1
    have rn := mode.2.2.1
    have rw := mode.2.2.2.1
    obtain ⟨a,b,c,d,ra,rb,rc,rd,coord,_⟩ := back I J N W ri rj rn rw
    exact (any l).mp ⟨a,b,c,d,(particle_exchange_mode w kc lp two three four third twice neg rt
      ra rb rc rd ri rj rn rw coord).mp mode⟩
  have backward : (∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l) →
      ∃ I J N W, SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W := by
    intro given
    obtain ⟨b,c,d,mode⟩ := (normal l).mpr given
    have ra := mode.1
    have rb := mode.2.1
    have rc := mode.2.2.1
    have rd := mode.2.2.2.1
    obtain ⟨I,J,N,W,ri,rj,rn,rw,coord,_⟩ := front e b c d ra rb rc rd
    exact ⟨I,J,N,W,am_rev coord.1,(particle_exchange_mode w kc lp two three four third twice neg rt
      ra rb rc rd ri rj rn rw coord).mpr mode⟩
  refine ⟨⟨forward,?_⟩,⟨?_,backward⟩⟩
  · intro given
    obtain ⟨I,J,N,W,_,mode⟩ := backward given
    exact ⟨I,J,N,W,mode⟩
  rintro ⟨I,J,N,W,_,mode⟩
  exact forward ⟨I,J,N,W,mode⟩

#print axioms particle_exchange_normal
#print axioms particle_exchange_separate
#print axioms particle_exchange_spectrum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
