import ThermalPassPast
import ThermalPassGreatest
import ThermalGainsReturn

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

/-- Finite returns of paired evaluation are fixed. Uniqueness of
    a nonempty return, count cofinality and full scalar precision
    for the measured contact energy are equivalent. -/
theorem thermal_period_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      let energy := ContactEnergyAt Q e o K L r s k
      let cofinal := ∀ g, ro_positive Q e o g → ∃ n, rc_count Q e o n ∧ ro_less Q e o g n
      let passed := fun g => ∃ i C y, energy i C ∧ am_mul Q e o g C y ∧ ro_less Q e o y e
      let settled := fun g => ∃ n, rc_count Q e o n ∧ (¬ SameRow Q n o) ∧
        ∀ i, rc_count Q e o i → RadialLe Q e o n i →
          ∀ C, energy i C → ∃ y, am_mul Q e o g C y ∧ ro_less Q e o y e
      let F := PairedOutputs Q e o K L
      let H' := ReachedRows Q e o K L
      let G' := fun z => ∃ B' : X → Prop, B' z ∧ ∀ a, B' a → F B' a
      let unique := ∀ B' : X → Prop, (∃ x, B' x) → PairPass Q e o K L B' B' →
        ∀ z, B' z ↔ H' z
      H' e ∧ (∀ z, F H' z ↔ H' z) ∧
      (∀ z, F G' z ↔ G' z) ∧ (∀ m, ro_real_square Q e o m → InsideRadii Q e o G' m) ∧
      (∀ z, H' z ↔ ∀ S' : (X → Prop) → Prop,
        (∀ U', S' U' → ∃ V', S' V' ∧ ∀ a, F V' a ↔ U' a) →
        ∀ U', S' U' → (∃ x, U' x) → U' z) ∧
      (∀ U', PairPass Q e o K L U' U' ↔ ∀ z, F U' z ↔ U' z) ∧
      (∀ U', PairPass Q e o K L U' U' →
        (∀ V', PairPass Q e o K L U' V' → ∀ z, V' z ↔ U' z) ∧
        (∀ z, U' z → G' z) ∧ (∀ x m, ¬ RadiusPeak Q e o U' x m) ∧
        (∀ q, ¬ SingleBlank Q e o L U' q) ∧
        ∀ V', PairPass Q e o K L V' V' →
          ((∀ z, U' z → V' z) ↔ ∀ x m, U' x → ap_value Q e o x x m → InsideRadii Q e o V' m)) ∧
      (∀ U' V', PairPass Q e o K L U' V' →
        (∀ x m, U' x → ap_value Q e o x x m → InsideRadii Q e o V' m) ∧
        ∀ q z, BlankOn Q e o L U' q z →
          SplitBlank Q e o L V' q ∧ ∃ a u, BlankOn Q e o L V' a u ∧ ro_less Q e o a q) ∧
      (∀ x q v, hs_read Q e o true e x e o q v →
        (ColdVanishes Q e o K x ↔ ∀ B' : X → Prop, (∃ y, B' y) →
          PairPass Q e o K L B' B' → SplitBlank Q e o L B' q)) ∧
      (∀ i, rc_count Q e o i → ¬ SameRow Q i o → ∃ C, energy i C) ∧
      (unique ↔ cofinal) ∧ (unique ↔ ∀ z, H' z ↔ G' z) ∧
      (unique ↔ ∀ x, ¬ SameRow Q x o → ColdVanishes Q e o K x) ∧
      (unique ↔ ∀ g, ro_positive Q e o g → passed g) ∧
      (unique ↔ ∀ g, ro_positive Q e o g → settled g) ∧
      (¬ PairPass Q e o K L (SameRow Q e) (SameRow Q e)) ∧
      (¬ PairPass Q e o K L H' (SameRow Q e)) ∧
      ∃ C, energy e C ∧ ro_positive Q e o C
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,s,_,_,_,_,_,u,G₁,G₂,two,three,_,_,_,_,_,_,_,_,_,eu,sg,rw,_⟩ :=
    thermal_raw_pair w kc lp
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  have existsAt := fun i => thermal_contact_energy_exists (i:=i) w ee kc lp two three five
  have data := fun i C => thermal_energy_stage (i:=i) (C:=C) w ee kc lp two three five eu sg rw
  have gains := fun g => thermal_energy_gain (g:=g) w existsAt data
  obtain ⟨he,fixed,least⟩ := thermal_pair_least w ee kc lp
  obtain ⟨big,rich,greatest⟩ := thermal_pass_greatest w ee kc lp
  have period := thermal_pass_period w ee kc lp two
  have only := thermal_pass_unique w ee kc lp two
  have hg := greatest _ (fun z => (fixed z).mpr)
  obtain ⟨C,read⟩ := existsAt e (count_one w) (am_one_live w)
  refine ⟨r,s,k,two,three,five,he,fixed,big,rich,thermal_pass_past w ee kc lp,period,?_,?_,
    fun _ _ _ => thermal_pass_cold w ee kc lp two,existsAt,only,?_,
    only.trans (thermal_cold_cofinal w kc two).symm,?_,?_,?_,?_,C,read,(data e C read).2.2.1⟩
  · intro U' loop
    have eq := (period U').mp loop
    obtain ⟨top,one,_⟩ := thermal_diagonal_closed w ee kc lp two (U':=U')
      (fun y d uy yd => (eq d).mp (.inl ⟨y,y,uy,uy,yd⟩))
    exact ⟨fun _ => thermal_pass_fixed eq,greatest U' (fun z => (eq z).mpr),top,one,
      fun _ => thermal_pass_order w ee kc lp two loop⟩
  · intro U' V' run
    exact ⟨thermal_pass_radii w kc run,fun _ _ => thermal_pass_split w ee kc lp two run⟩
  · refine ⟨fun uniq z => (uniq _ ⟨e,hg e he⟩ (thermal_pass_step big) z).symm,?_⟩
    intro all B' live loop z
    have eq := (period B').mp loop
    exact ⟨fun bz => (all z).mpr (greatest B' (fun y => (eq y).mpr) z bz),
      least B' live (fun y => (eq y).mp) z⟩
  · exact only.trans ⟨fun co g pg => (gains g pg).1.mp (co g pg),
      fun pass g pg => (gains g pg).1.mpr (pass g pg)⟩
  · exact only.trans ⟨fun co g pg => (gains g pg).2.mp (co g pg),
      fun pass g pg => (gains g pg).2.mpr (pass g pg)⟩
  · intro loop
    obtain ⟨y,_,ey,yy,lt⟩ := thermal_pass_radii w kc loop e e am_refl (ap_scalar w am_unit)
    exact ro_strict w lt (ap_unique w (ap_compat w (ap_scalar w am_unit) ey ey am_refl) yy)
  exact fun restart => am_one_live w ((thermal_pass_fixed fixed restart o).mpr ((thermal_reached_fixed w _ _).1 o am_refl))

#print axioms thermal_period_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
