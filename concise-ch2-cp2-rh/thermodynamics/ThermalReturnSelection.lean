import ThermalReturnFinite
import ThermalReturnGreatest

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

/-- The tests of excess energy determine inclusion of all returning
    collections. Exactly one of these resolves every positive scalar
    gain. We give an exact criterion for the least nonempty return
    to do so without assuming it has this property. -/
theorem thermal_return_selection (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let F := PairedOutputs Q e o K L
    let G' := fun z => ∃ W' : X → Prop, W' z ∧ ∀ a, W' a → F W' a
    let H' := ReachedRows Q e o K L
    let result :=
      ∃ r s k c g d H B, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
        am_mul Q e o r r c ∧ am_mul Q e o s r g ∧ am_mul Q e o s s d ∧
        am_mul Q e o g g H ∧ am_mul Q e o r B e ∧
        ro_positive Q e o e ∧
        (∀ x, ∃ m p T S E, DiagonalEnergy Q e o K L r s x m p T S E) ∧
        (∀ x a m p T S E, ap_value Q e o x x a →
          DiagonalEnergy Q e o K L r s x m p T S E →
          RadialLe Q e o e m ∧ ro_less Q e o a m ∧ am_mul Q e o m p e ∧
          ro_positive Q e o T ∧ ro_positive Q e o S ∧
          (∃ b z, K x x b ∧ ap_value Q e o b b m ∧ Q b z ∧ L b z o ∧
            NearestContact Q e o (SameRow Q b) z p) ∧
          PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
          ∃ F G h n z l y t u P' C' h' j',
            (∃ i, IntrinsicSum Q m p i ∧ IntrinsicSum Q r i F) ∧
            IntrinsicSum Q e m h ∧ am_mul Q e o h h n ∧ am_mul Q e o m F n ∧
            am_mul Q e o s F z ∧ IntrinsicSum Q z c l ∧
            IntrinsicSum Q B y E ∧ ro_positive Q e o y ∧ am_mul Q e o l y g ∧
            (∃ q, am_mul Q e o r E q ∧ IntrinsicSum Q q G c) ∧
            IntrinsicSum Q T T t ∧ IntrinsicSum Q S S u ∧ IntrinsicSum Q t u e ∧
            ro_positive Q e o u ∧ RadialLe Q e o u t ∧ ro_less Q e o t e ∧
            am_mul Q e o t u P' ∧ am_mul Q e o F P' e ∧ am_mul Q e o c P' C' ∧
            IntrinsicSum Q s C' h' ∧ am_mul Q e o g P' j' ∧ am_mul Q e o h' y j' ∧
            ∀ y', am_mul Q e o h' y' j' ↔ SameRow Q y' y) ∧
        (∀ R' V', PairPass Q e o K L R' V' →
          (∀ x m p T S E, R' x → DiagonalEnergy Q e o K L r s x m p T S E →
            ∃ y n q T' S' E', V' y ∧ DiagonalEnergy Q e o K L r s y n q T' S' E' ∧
              ro_less Q e o m n ∧ ro_less Q e o q p ∧ ro_less Q e o T T' ∧
              ro_less Q e o S' S ∧ ro_less Q e o B E' ∧ ro_less Q e o E' E) ∧
          ∀ a, ro_positive Q e o a → ResolvesEnergy Q e o K L r s B R' a →
            ResolvesEnergy Q e o K L r s B V' a) ∧
        (∀ R', PairPass Q e o K L R' R' →
          (∀ a, ro_positive Q e o a →
            (ResolvesEnergy Q e o K L r s B R' a ↔ InsideRadii Q e o R' a) ∧
            (ResolvesEnergy Q e o K L r s B R' a ↔
              ∃ x m p T S E y b W R j A G N l u v, R' x ∧
                DiagonalEnergy Q e o K L r s x m p T S E ∧
                IntrinsicSum Q B y E ∧ ro_positive Q e o y ∧ am_mul Q e o a y b ∧ ro_less Q e o b e ∧
                ModeGeometry Q e o K L r s S W R p j A G N ∧
                EntropyBand Q e o A N l u ∧ IntrinsicSum Q A A u ∧
                ro_positive Q e o S ∧ ro_less Q e o S p ∧ ro_less Q e o p l ∧
                RadialLe Q e o l u ∧ am_mul Q e o a u v ∧ ro_less Q e o v e)) ∧
          (∀ V', PairPass Q e o K L V' V' → ((∀ z, R' z → V' z) ↔
            ∀ a, ro_positive Q e o a → ResolvesEnergy Q e o K L r s B R' a →
              ResolvesEnergy Q e o K L r s B V' a)) ∧
          ∀ V', PairPass Q e o K L R' V' →
            (∀ z, V' z ↔ R' z) ∧ (∀ x m, ¬ RadiusPeak Q e o V' x m) ∧
            (∀ z p, ¬ NearestContact Q e o V' z p) ∧ ¬ (∀ z, V' z ↔ SameRow Q e z)) ∧
        (PairPass Q e o K L G' G' ∧ (∀ a, ro_positive Q e o a → ResolvesEnergy Q e o K L r s B G' a) ∧
          ∀ R', PairPass Q e o K L R' R' →
            ((∀ z, R' z ↔ G' z) ↔ ∀ a, ro_positive Q e o a → ResolvesEnergy Q e o K L r s B R' a)) ∧
        H' e ∧ PairPass Q e o K L H' H' ∧
        (∀ R' : X → Prop, (∃ x, R' x) → PairPass Q e o K L R' R' → ∀ z, H' z → R' z) ∧
        (∀ a, ro_positive Q e o a →
          (ResolvesEnergy Q e o K L r s B H' a ↔ ∃ j, rc_count Q e o j ∧ ro_less Q e o a j) ∧
          (ResolvesEnergy Q e o K L r s B H' a ↔
            ∃ i T S E x v, ¬ SameRow Q i o ∧
              WeightedEnergy Q e o K L r s k i T S E ∧ IntrinsicSum Q B x E ∧
              am_mul Q e o a x v ∧ ro_less Q e o v e)) ∧
        ((∀ R' : X → Prop, (∃ x, R' x) → PairPass Q e o K L R' R' → ∀ z, R' z ↔ H' z) ↔
          ∀ a, ro_positive Q e o a → ResolvesEnergy Q e o K L r s B H' a)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro F G' H' result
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
  obtain ⟨cg,_,_⟩ := thermal_excess_units w two three four six
  obtain ⟨H,gg,_⟩ := am_total w (am_star_axis w (rc_self w cg)) g
  obtain ⟨B,_,half,_⟩ := thermal_divide w pr (ro_unit w)
  obtain ⟨he,fixed,least⟩ := thermal_pair_least w ee kc lp
  have finite := fun a => thermal_return_finite (a:=a) w ee kc lp two three five four six nine gg half
  refine ⟨r,s,k,c,g,d,H,B,two,three,five,four,six,nine,gg,half,ro_unit w,
    thermal_return_reading w ee kc lp two three,
    fun _ _ _ _ _ _ _ => thermal_return_local w ee kc lp two three four six nine half,?_,?_,
    thermal_return_greatest w ee kc lp two three four six nine half,he,thermal_pass_step fixed,?_,finite,?_⟩
  · intro R' V' run
    exact ⟨fun _ _ _ _ _ _ => thermal_return_move w ee kc lp two three four six nine half run,
      fun _ => thermal_return_preserve w ee kc lp two three four six nine half run⟩
  · intro R' loop
    exact ⟨fun _ => thermal_return_test w ee kc lp two three four six nine half loop,
      fun _ => thermal_return_order w ee kc lp two three four six nine half loop,
      fun _ => thermal_return_no_restart w ee kc lp two loop⟩
  · intro R' live loop
    exact least R' live (fun z => ((thermal_pass_period w ee kc lp two R').mp loop z).mp)
  exact (thermal_pass_unique w ee kc lp two).trans
    ⟨fun co a pa => (finite a pa).1.mpr (co a pa),
     fun full a pa => (finite a pa).1.mp (full a pa)⟩

#print axioms thermal_return_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
