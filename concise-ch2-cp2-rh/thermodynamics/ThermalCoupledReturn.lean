import RHPolarSelection
import ThermalCoupledStages
import ThermalCoupledUnique
import ThermalCoupledCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Coupled entropy and energy from the locked datum. At every pair
    of reciprocal first radii the complementary ratios are recovered
    and every coupled measurement agrees. The actual continuations
    strictly separate the direct readings of the four measured cells. -/
theorem thermal_coupled_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s c k d, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      am_mul Q e o r r c ∧ IntrinsicSum Q r s k ∧ am_mul Q e o s s d ∧
      rc_count Q e o e ∧ ¬ SameRow Q e o ∧
      (∀ m p, rc_count Q e o m → ¬ SameRow Q m o → am_mul Q e o m p e →
        ∃ T S t u F G a b A N U V h l j,
          PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
          ro_positive Q e o T ∧ ro_positive Q e o S ∧
          IntrinsicSum Q T T t ∧ IntrinsicSum Q S S u ∧ IntrinsicSum Q t u e ∧
          CoupledModes Q e o K L r s m p T S F G a b A N U V ∧
          am_mul Q e o s h k ∧ ro_positive Q e o h ∧
          IntrinsicSum Q A h l ∧ IntrinsicSum Q A A j ∧ EntropyBand Q e o A N l j) ∧
      (∀ m p T S F G a b A N U V, am_mul Q e o m p e →
        CoupledModes Q e o K L r s m p T S F G a b A N U V →
        (∃ t u, IntrinsicSum Q T T t ∧ IntrinsicSum Q S S u ∧ IntrinsicSum Q t u e) ∧
        (∀ T' S' F' G' a' b' A' N' U' V',
          CoupledModes Q e o K L r s m p T' S' F' G' a' b' A' N' U' V' →
          SameRow Q T T' ∧ SameRow Q S S' ∧ SameRow Q F F' ∧ SameRow Q G G' ∧
          SameRow Q a a' ∧ SameRow Q b b' ∧ SameRow Q A A' ∧ SameRow Q N N' ∧
          SameRow Q U U' ∧ SameRow Q V V') ∧
        (IntrinsicSum Q m p a ∧ IntrinsicSum Q a b A ∧
        IntrinsicSum Q r a F ∧ am_mul Q e o F G N ∧
        ro_positive Q e o F ∧ ro_positive Q e o G ∧ ro_positive Q e o N ∧
        (∃ v, hs_pair Q e o true e v e v N) ∧
        (∃ x y, IntrinsicSum Q e m x ∧ am_mul Q e o x x y ∧ am_mul Q e o m F y) ∧
        (∃ j l, IntrinsicSum Q r b j ∧ am_mul Q e o s j l ∧ am_mul Q e o c G l) ∧
        (∃ z l h, am_mul Q e o s F z ∧ IntrinsicSum Q z c l ∧
          am_mul Q e o l G h ∧ am_mul Q e o d F h) ∧
        ∃ i j h v, am_mul Q e o F i e ∧ am_mul Q e o G j e ∧
          am_mul Q e o c i h ∧ IntrinsicSum Q s h v ∧ am_mul Q e o d j v) ∧
        (IntrinsicSum Q e U V ∧
          ∃ h k', am_mul Q e o r A h ∧ IntrinsicSum Q h b k' ∧ am_mul Q e o c V k') ∧
        ∃ x W i j B H R y z k l C I J,
          ModeGeometry Q e o K L r s T x W i j B H R ∧ SameRow Q i m ∧
          ModeGeometry Q e o K L r s S y z k l C I J ∧ SameRow Q k p ∧
          IntrinsicSum Q B C A ∧ am_mul Q e o R J N ∧
          ∀ u v, EntropyBand Q e o A N u v ↔
            ∃ x₁ x₂ y₁ y₂, EntropyBand Q e o B R x₁ x₂ ∧ EntropyBand Q e o C J y₁ y₂ ∧
              IntrinsicSum Q x₁ y₁ u ∧ IntrinsicSum Q x₂ y₂ v) ∧
      ∀ i, rc_count Q e o i → ¬ SameRow Q i o →
        ∃ E' x m z p, RetentionAfter Q e o K L (SameRow Q o) i E' ∧
          RadiusPeak Q e o E' x m ∧ NearestContact Q e o E' z p ∧ Q x z ∧
          rc_count Q e o m ∧ ¬ SameRow Q m o ∧ am_mul Q e o m p e ∧
          ∃ T S t u F G a b A N U V h l j,
            PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
            ro_positive Q e o T ∧ ro_positive Q e o S ∧
            IntrinsicSum Q T T t ∧ IntrinsicSum Q S S u ∧ IntrinsicSum Q t u e ∧
            CoupledModes Q e o K L r s m p T S F G a b A N U V ∧
            am_mul Q e o s h k ∧ ro_positive Q e o h ∧
            IntrinsicSum Q A h l ∧ IntrinsicSum Q A A j ∧ EntropyBand Q e o A N l j ∧
            ∀ g, rc_count Q e o g → ¬ SameRow Q g o →
              ∃ f' H' y n z' v, IntrinsicSum Q i g f' ∧ RetentionAfter Q e o K L E' g H' ∧
                RetentionAfter Q e o K L (SameRow Q o) f' H' ∧ (∀ q, E' q → H' q) ∧
                RadiusPeak Q e o H' y n ∧ NearestContact Q e o H' z' v ∧ Q y z' ∧
                rc_count Q e o n ∧ am_mul Q e o n v e ∧ ro_less Q e o m n ∧ ro_less Q e o v p ∧
                ∃ T' S' t' u' F' G' a' b' A' N' U' V' h' l' j',
                  PeakRatio Q e o K L r s n T' ∧ PeakRatio Q e o K L r s v S' ∧
                  ro_positive Q e o T' ∧ ro_positive Q e o S' ∧
                  IntrinsicSum Q T' T' t' ∧ IntrinsicSum Q S' S' u' ∧ IntrinsicSum Q t' u' e ∧
                  CoupledModes Q e o K L r s n v T' S' F' G' a' b' A' N' U' V' ∧
                  am_mul Q e o s h' k ∧ ro_positive Q e o h' ∧
                  IntrinsicSum Q A' h' l' ∧ IntrinsicSum Q A' A' j' ∧ EntropyBand Q e o A' N' l' j' ∧
                  (∃ z, K x x z ∧ H' z ∧ ro_less Q e o j z ∧ ro_less Q e o z n) ∧
                  ro_less Q e o j A' ∧ ro_less Q e o j l' ∧
                  (∀ c d i f, EntropyBand Q e o A N c d → EntropyBand Q e o A' N' i f → ro_less Q e o c f) ∧
                  ro_less Q e o F F' ∧ ro_less Q e o G G' ∧ ro_less Q e o a a' ∧ ro_less Q e o b b' ∧
                  ro_less Q e o A A' ∧ ro_less Q e o N N' ∧
                  (∃ h, ro_positive Q e o h ∧ IntrinsicSum Q T h T' ∧ IntrinsicSum Q S' h S) ∧
                  IntrinsicSum Q e U V ∧ IntrinsicSum Q e U' V' ∧
                  ∃ h, ro_positive Q e o h ∧ IntrinsicSum Q U h U' ∧ IntrinsicSum Q V h V'
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨s,three⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨c,four,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) r
  obtain ⟨d,nine,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) s
  refine ⟨r,s,c,k,d,two,three,four,five,nine,count_one w,am_one_live w,
    fun _ _ cm nm mp => thermal_coupled_at w k' l' two three five cm nm mp,?_,
    fun _ ci ni => thermal_coupled_stages w ee k' l' two three five four nine ci ni⟩
  intro m p T S F G a b A N U V mp pair
  obtain ⟨t,u,tt,ss,tu⟩ := (thermal_coupled_complement w two mp pair).1
  exact ⟨⟨t,u,tt,ss,tu⟩,thermal_coupled_unique w two three four nine mp pair,
    thermal_coupled_products w two three four nine mp tt ss tu pair,
    thermal_coupled_energy w two three four tt ss tu pair,thermal_coupled_cut w pair⟩

#print axioms thermal_coupled_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
