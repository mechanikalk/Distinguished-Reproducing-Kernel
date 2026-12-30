import ThermalExcessAt
import ThermalExcessLower
import ThermalExcessEndpoint
import ThermalExcessPrecision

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

/-- The excess above the half unit is a measured product and
    a quotient of finite counts. Finite readings always retain
    a positive gap. The tests for resolving all scalar gains by
    energy and by cold entropy are equivalent. -/
theorem thermal_excess_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s k c g d H B, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
        am_mul Q e o r r c ∧ am_mul Q e o s r g ∧ am_mul Q e o s s d ∧
        am_mul Q e o g g H ∧ am_mul Q e o r B e ∧
        rc_count Q e o e ∧ (¬ SameRow Q e o) ∧ ro_positive Q e o e ∧
        rc_count Q e o r ∧ (¬ SameRow Q r o) ∧
        (∀ i, RadialLe Q e o i i) ∧
        (∀ i, rc_count Q e o i → ¬ SameRow Q i o → ∃ T S E, WeightedEnergy Q e o K L r s k i T S E) ∧
        (∀ i T S E, ¬ SameRow Q i o → WeightedEnergy Q e o K L r s k i T S E →
          ∃ m p F G a b A N U V z l j x y h n X₁ B₁ Z₁ X₂ B₂ Z₂ Z,
            rc_count Q e o m ∧ ¬ SameRow Q m o ∧ RadialLe Q e o i m ∧ am_mul Q e o m p e ∧
            CoupledModes Q e o K L r s m p T S F G a b A N U V ∧
            (∃ A' N', ContactModes Q e o K L r s i S p A' N') ∧
            am_mul Q e o s F z ∧ IntrinsicSum Q z c l ∧
            ro_less Q e o m l ∧ rc_count Q e o j ∧ ro_less Q e o l j ∧
            IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧ am_mul Q e o l x g ∧
            am_mul Q e o r x y ∧ (∃ t, am_mul Q e o H Z t ∧ am_mul Q e o s t y) ∧
            IntrinsicSum Q m e h ∧ IntrinsicSum Q h h n ∧ am_mul Q e o n T m ∧ am_mul Q e o n S e ∧
            ModeReading Q e o K L n m X₁ B₁ Z₁ ∧ ModeReading Q e o K L n e X₂ B₂ Z₂ ∧
            am_mul Q e o Z₁ Z₂ Z ∧ ro_positive Q e o Z ∧
            (∃ v, EmittedProduct Q e o K L n m e
              (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v ∧
              ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
            (∀ t, (∀ v, EmittedProduct Q e o K L n m e
              (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v → RadialLe Q e o v t) ↔
              RadialLe Q e o Z t) ∧
            ro_less Q e o B E ∧ (¬ SameRow Q E B) ∧
            (∀ t u, IntrinsicSum Q T T t → IntrinsicSum Q S S u →
              ro_positive Q e o u ∧ RadialLe Q e o u t ∧ ro_less Q e o t e) ∧
            (∃ t u P' C' h' j', IntrinsicSum Q T T t ∧ IntrinsicSum Q S S u ∧
              IntrinsicSum Q t u e ∧ am_mul Q e o t u P' ∧ am_mul Q e o F P' e ∧
              am_mul Q e o c P' C' ∧ IntrinsicSum Q s C' h' ∧ am_mul Q e o g P' j' ∧
              am_mul Q e o h' x j' ∧ ∀ y', am_mul Q e o h' y' j' ↔ SameRow Q y' x) ∧
            (∀ a, ro_positive Q e o a →
              ∃ b v, am_mul Q e o a g b ∧ am_mul Q e o a x v ∧
                (ro_less Q e o v e ↔ ro_less Q e o b l)) ∧
            (∀ a, rc_count Q e o a → ¬ SameRow Q a o →
              ∃ n, rc_count Q e o n ∧ ro_less Q e o i n ∧
                ∀ j, rc_count Q e o j → RadialLe Q e o n j →
                  (∃ T' S' E', WeightedEnergy Q e o K L r s k j T' S' E') ∧
                  ∀ T' S' E', WeightedEnergy Q e o K L r s k j T' S' E' →
                    ∃ y v, IntrinsicSum Q B y E' ∧ ro_positive Q e o y ∧
                      am_mul Q e o a y v ∧ ro_less Q e o v x) ∧
            ∃ q t a' b' y' u i', IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t ∧
              IntrinsicSum Q a' i' q ∧ IntrinsicSum Q b' u t ∧ am_mul Q e o u m i' ∧
              IntrinsicSum Q y' u e ∧ ro_positive Q e o u ∧
              SpanReach Q e o y' b' ∧ SpanReach Q e o y' t ∧
              ∀ v w', IntrinsicSum Q v w' e → ro_positive Q e o w' →
                SpanReach Q e o v b' → SpanReach Q e o v t →
                ∃ C₁ C₂ G₁ G₂ D J, IntrinsicSum Q q C₁ e ∧ IntrinsicSum Q a' C₂ e ∧
                  IntrinsicSum Q t G₁ e ∧ IntrinsicSum Q b' G₂ e ∧
                  WindowBox Q e o v w' C₁ C₂ G₁ G₂ D ∧ WindowBox Q e o v w' i' i' u u J ∧
                  rc_count Q e o D ∧ ro_positive Q e o D ∧ rc_count Q e o J ∧ ro_positive Q e o J ∧
                  am_mul Q e o D Z J ∧
                  ∀ D' J', WindowBox Q e o v w' C₁ C₂ G₁ G₂ D' → WindowBox Q e o v w' i' i' u u J' →
                    ∀ W, (∃ f' h' a'' b'', am_mul Q e o r W f' ∧ am_mul Q e o D' f' h' ∧
                      am_mul Q e o H J' a'' ∧ am_mul Q e o s a'' b'' ∧ IntrinsicSum Q D' b'' h') ↔ SameRow Q W E) ∧
        (∀ a, rc_count Q e o a → ¬ SameRow Q a o →
          ∃ i, am_mul Q e o a g i ∧ rc_count Q e o i ∧ ¬ SameRow Q i o ∧
            ∀ j, rc_count Q e o j → RadialLe Q e o i j →
              (∃ T S E, WeightedEnergy Q e o K L r s k j T S E) ∧
              ∀ T S E, WeightedEnergy Q e o K L r s k j T S E →
                ∃ x y p A N l u v, IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧
                am_mul Q e o a x y ∧ ro_less Q e o y e ∧
                ContactModes Q e o K L r s j S p A N ∧ EntropyBand Q e o A N l u ∧
                IntrinsicSum Q A A u ∧ ro_positive Q e o S ∧ ro_less Q e o S p ∧
                ro_less Q e o p l ∧ RadialLe Q e o l u ∧ am_mul Q e o a u v ∧ ro_less Q e o v e) ∧
        (∀ z, ro_positive Q e o z →
          (EnergyLower Q e o K L r s k B z ↔
            ∀ a, rc_count Q e o a → ¬ SameRow Q a o →
              ∃ b, am_mul Q e o a z b ∧ ro_less Q e o b e) ∧
          (EnergyLower Q e o K L r s k B z →
            ∃ y, IntrinsicSum Q z z y ∧ ro_less Q e o z y ∧ EnergyLower Q e o K L r s k B y)) ∧
        (∀ t u, IntrinsicSum Q t u e →
          ((∃ P' C' h j, am_mul Q e o t u P' ∧ am_mul Q e o c P' C' ∧ IntrinsicSum Q s C' h ∧
            am_mul Q e o g P' j ∧ am_mul Q e o h o j) ↔
           (SameRow Q t o ∧ SameRow Q u e) ∨ (SameRow Q t e ∧ SameRow Q u o))) ∧
        (∀ t u, IntrinsicSum Q t u e →
          ((RadialLe Q e o u t ∧ ∃ P' C' h j, am_mul Q e o t u P' ∧ am_mul Q e o c P' C' ∧
            IntrinsicSum Q s C' h ∧ am_mul Q e o g P' j ∧ am_mul Q e o h o j) ↔
           SameRow Q t e ∧ SameRow Q u o)) ∧
        let resolves := ∀ a, ro_positive Q e o a → ∃ i T S E x v, ¬ SameRow Q i o ∧
          WeightedEnergy Q e o K L r s k i T S E ∧ IntrinsicSum Q B x E ∧
          am_mul Q e o a x v ∧ ro_less Q e o v e
        (resolves ↔ ∀ a, ro_positive Q e o a → ∃ i, rc_count Q e o i ∧ ro_less Q e o a i) ∧
        (resolves ↔ ∀ a, ro_positive Q e o a → ∃ n T p A N l u v, ¬ SameRow Q n o ∧
          ContactModes Q e o K L r s n T p A N ∧ EntropyBand Q e o A N l u ∧
          am_mul Q e o a u v ∧ ro_less Q e o v e) ∧
        (resolves ↔ ∀ a, ro_positive Q e o a → ∃ i b, rc_count Q e o i ∧ ¬ SameRow Q i o ∧
          am_mul Q e o a g b ∧ RadialLe Q e o b i ∧
          ∀ j, rc_count Q e o j → RadialLe Q e o i j →
            (∃ T S E, WeightedEnergy Q e o K L r s k j T S E) ∧
            ∀ T S E, WeightedEnergy Q e o K L r s k j T S E →
              ∃ x y p A N l u v, IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧
              am_mul Q e o a x y ∧ ro_less Q e o y e ∧
              ContactModes Q e o K L r s j S p A N ∧ EntropyBand Q e o A N l u ∧
              IntrinsicSum Q A A u ∧ ro_positive Q e o S ∧ ro_less Q e o S p ∧
              ro_less Q e o p l ∧ RadialLe Q e o l u ∧ am_mul Q e o a u v ∧ ro_less Q e o v e)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨s,three⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  have ce := count_one w
  have cr := rc_succ ce two
  obtain ⟨c,four,_⟩ := am_total w (am_star_axis w (rc_self w cr)) r
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have rs := am_star_axis w (rc_self w (rc_succ cr three))
  obtain ⟨g,six,_⟩ := am_total w rs r
  obtain ⟨d,nine,_⟩ := am_total w rs s
  obtain ⟨cg,pg,_⟩ := thermal_excess_units w two three four six
  obtain ⟨H,gg,_⟩ := am_total w (am_star_axis w (rc_self w cg)) g
  obtain ⟨B,_,half,_⟩ := thermal_divide w pr (ro_unit w)
  refine ⟨r,s,k,c,g,d,H,B,two,three,five,four,six,nine,gg,half,ce,am_one_live w,ro_unit w,
    cr,pr.2,fun _ => thermal_le_same w am_refl,fun _ => thermal_excess_reading w ee kc lp two three five four,
    fun _ _ _ _ => thermal_excess_at w ee kc lp two three five four six nine gg half,?_,
    thermal_excess_lower w ee kc lp two three five four six nine gg half,
    thermal_excess_endpoint w two three four six,
    thermal_excess_oriented w two three four six,
    thermal_excess_precision w ee kc lp two three five four six nine gg half⟩
  intro a ca na
  have pa : ro_positive Q e o a := ⟨roc_nonnegative w ca,na⟩
  obtain ⟨i,ag,_⟩ := am_total w (am_star_axis w (rc_self w ca)) g
  have pi := ro_times w pa pg ag
  refine ⟨i,ag,count_mul w ca cg ag,pi.2,?_⟩
  intro j cj ij
  have pj := (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp pi) ij)
  exact ⟨thermal_excess_reading w ee kc lp two three five four cj pj.2,
    fun _ _ _ => thermal_excess_tail w ee kc lp two three five four six nine gg half pa ag ij⟩

#print axioms thermal_excess_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
