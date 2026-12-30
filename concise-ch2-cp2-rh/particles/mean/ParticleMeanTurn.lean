import ParticleMeanOrder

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

/-- Each of the three products selects the same multiplier on
    the original graph. The map agrees everywhere with the one
    measured in the unit-mean calculation. -/
theorem particle_mean_turn (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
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
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let mix := fun (s : X) (H' : X → X → Prop) =>
      (∀ u v, maps s H' e u → maps s H' f v →
        F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
          am_star Q e o s k ∧ am_mul Q e o k k l ∧
          NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
      (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
      (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    (∀ H', passes H' →
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (maps s H') ∧ TableAction L (maps s H') ∧
        am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s H' ∧
        ∀ I' J', PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
      SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
          ∀ u, Aligned Q e u → ¬ SameRow Q u o →
            (returns u H' I' J' ↔ SameRow Q u s) ∧
            (returns u I' J' H' ↔ SameRow Q u s) ∧
            (returns u J' H' I' ↔ SameRow Q u s)) →
    ∀ H' I' J' j v, cycle H' I' J' → am_mul Q e o v j e → passes (scale v H') →
    ∃ s u, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      Aligned Q e u ∧ ¬ SameRow Q u o ∧ am_mul Q e o s v u ∧ am_mul Q e o u j s ∧
      TableAction K (maps u H') ∧ TableAction L (maps u H') ∧
      Equivalent (maps u H') (maps s (scale v H')) ∧
      am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s (scale v H') ∧
      ∀ q, Aligned Q e q → ¬ SameRow Q q o →
      (returns q H' I' J' ↔ SameRow Q q u) ∧
      (returns q I' J' H' ↔ SameRow Q q u) ∧
      (returns q J' H' I' ↔ SameRow Q q u) := by
  intro scale cycle passes maps mix returns old H' I' J' j v
  rintro ⟨ph,pi,pj,ih,ji,hj⟩ vj pass
  have rv := ad_axis w vj
  have nv : ¬ SameRow Q v o := fun h => am_one_live w ((am_zero w vj).mpr (.inl h))
  obtain ⟨s,rs,ns,sz,act,_,ss,sd,weight,all⟩ := old _ pass
  obtain ⟨u,sv,_⟩ := am_total w rs v
  have ru := am_closed w sv rv
  have nu : ¬ SameRow Q u o := fun h => ((am_zero w sv).mp h).elim ns nv
  have uj := am_compose w sv vj (am_one_right w rs)
  have rescale := (particle_power_space w kc lp r).2.1.1
  have eq : Equivalent (scale u H') (scale s (scale v H')) :=
    fun x y => (particle_mean_scale w rv sv H' x y).symm
  obtain ⟨ck,cl⟩ := particle_mean_action w kc lp two three (rescale u _ ru ph) eq act
  have laws := all _ _ (rescale v _ rv pi) (rescale v _ rv pj)
    (section_scale (F:=I') (G:=H') (R:=R') (a:=v) ih)
    (section_scale (F:=J') (G:=I') (R:=R') (a:=v) ji)
    (section_scale (F:=H') (G:=J') (R:=R') (a:=v) hj)
  refine ⟨s,u,rs,ns,sz,ru,nu,sv,uj,ck,cl,particle_mean_area eq,ss,sd,weight,?_⟩
  intro q rq nq
  exact ⟨particle_mean_change w vj sv H' I' J' (fun b rb nb => (laws b rb nb).1) q rq nq,
    particle_mean_change w vj sv I' J' H' (fun b rb nb => (laws b rb nb).2.1) q rq nq,
    particle_mean_change w vj sv J' H' I' (fun b rb nb => (laws b rb nb).2.2) q rq nq⟩

#print axioms particle_mean_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
