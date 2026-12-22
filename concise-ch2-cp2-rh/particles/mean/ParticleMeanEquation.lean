import ParticleMeanSixth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' E' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The exact, unscaled maps are characterized by their three
    measurements. The two endpoints are conjugates and the mean
    is the inverse gap. The converse applies to every full cycle. -/
theorem particle_mean_equation (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b Z a)
    (norm : NormAt Q e o Z t) (rz : Aligned Q e Z) (nz : ¬ SameRow Q Z o)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    (∀ H', passes H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔ passes (scale Z H'))) →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) := by
  intro scale cycle passes read test exacts H' I' J' orbit
  have ph := orbit.1
  have ps := (particle_power_space w kc lp r).2.1.1 Z H' rz ph
  constructor
  · intro hit
    have pass := (exacts H' I' J' orbit).mp hit
    obtain ⟨_,unit,c,q,u,n,⟨i,ei,zi⟩,⟨k,fk,zk⟩,cu,uq,cn,rn⟩ := (test _).mp pass
    have ri := particle_section_aligned w kc ph.1 ei
    have ik := (particle_mean_star w phases gap norm nz ri zi zk).mpr ⟨u,cu,uq⟩
    have size := (particle_mean_sixth w norm ri zi).mpr ⟨n,⟨u,cu,cn⟩,rn⟩
    obtain ⟨j,_,row⟩ := means H' ph
    have mj := (row j).mpr am_refl
    obtain ⟨_,_,other⟩ := means _ ps
    obtain ⟨d,zj,_⟩ := am_total w rz j
    have de := am_trans ((other d).mp (times _ _ _ _ mj zj)) (am_rev ((other e).mp unit))
    exact ⟨i,j,k,ei,fk,mj,am_reverse w (am_move w zj am_refl am_refl de),ik,size⟩
  rintro ⟨i,j,k,ei,fk,mj,jz,ik,size⟩
  obtain ⟨c,zi,_⟩ := am_total w rz i
  obtain ⟨q,zk,_⟩ := am_total w rz k
  have ri := am_star_axis w ik
  obtain ⟨u,cu,uq⟩ := (particle_mean_star w phases gap norm nz ri zi zk).mp ik
  obtain ⟨n,⟨v,cv,cn⟩,rn⟩ := (particle_mean_sixth w norm ri zi).mp size
  have vu := am_star_congr w cv cu am_refl
  exact (exacts H' I' J' orbit).mpr ((test _).mpr
    ⟨ps,times _ _ _ _ mj (am_reverse w jz),c,q,u,n,⟨i,ei,zi⟩,⟨k,fk,zk⟩,cu,uq,
      am_move w cn am_refl vu am_refl,rn⟩)

#print axioms particle_mean_equation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
