import RHPolarSelection
import ThermalColdReached
import ThermalColdCofinal
import ThermalNoLabelCopy
import ThermalRetentionPeriod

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

/-- Keep both the finite observation and its full closure in the
    same solution. Cold suppression, count detection, and the eventual
    split are equivalent. Saturation of the emitted labels cannot give
    an induced copy of a solution. -/
theorem thermal_saturation_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let H := ReachedRows Q e o K L
    let E := TableLabels K L
    let result :=
      (∀ z, SameRow Q o z → H z) ∧ (∀ z, RetainedRows Q e o K L H z ↔ H z) ∧
      (∀ U' : X → Prop, (∀ z, SameRow Q o z → U' z) →
        (∀ z, RetainedRows Q e o K L U' z → U' z) → ∀ z, H z → U' z) ∧
      (∀ z, H z → E z) ∧ (∀ z, E z ↔ ∃ a, hs_cube Q e o a z) ∧
      (∀ z, RetainedRows Q e o K L E z ↔ E z) ∧
      (∀ z, Contact.Next K L E z ↔ E z) ∧
      (∀ x y, E x → E y → ∃ p u v, K p e u ∧ K e p v ∧
        (∀ z, K x y z ↔ K u v z) ∧ ∀ z, L x y z ↔ L u v z) ∧
      (∃ j f, Q j e ∧ Q j f ∧ ¬ Q e f ∧ ¬ E j) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) i B C, R i i → rax_solution R i B C →
        ∀ g : Y → X, (∀ a b, R a b ↔ Q (g a) (g b)) → ¬ ∀ y, E (g y)) ∧
      (∀ n, rc_count Q e o n → ∀ U', ∃ V', RetentionAfter Q e o K L U' n V') ∧
      (∀ n U' V', ¬ SameRow Q n o → RetentionAfter Q e o K L U' n V' →
        ((∀ z, V' z ↔ U' z) ↔ ∀ z, RetainedRows Q e o K L U' z ↔ U' z)) ∧
      (∀ U' V' : X → Prop, (∀ y d, U' y → K y y d → V' d) →
        ∀ q z, BlankOn Q e o L U' q z → SplitBlank Q e o L V' q ∧
          ∃ a u, BlankOn Q e o L V' a u ∧ ro_less Q e o a q) ∧
      (∀ U' : X → Prop, (∀ y d, U' y → K y y d → U' d) →
        (∀ x r, ¬ RadiusPeak Q e o U' x r) ∧ (∀ q, ¬ SingleBlank Q e o L U' q)) ∧
      (∀ q, ¬ SingleBlank Q e o L H q) ∧
      (∀ n V', ¬ SameRow Q n o → RetentionAfter Q e o K L (SameRow Q o) n V' →
        ∃ t, SingleBlank Q e o L V' t ∧ SplitBlank Q e o L H t) ∧
      (∀ x, ∃ q v, hs_read Q e o true e x e o q v) ∧
      (∀ x q v, hs_read Q e o true e x e o q v →
        (ColdVanishes Q e o K x ↔ ∃ n b, rc_count Q e o n ∧
          am_mul Q e o n q b ∧ ro_less Q e o e b) ∧
        (ColdVanishes Q e o K x ↔ ∃ z, BlankOn Q e o L H q z) ∧
        (ColdVanishes Q e o K x ↔ SplitBlank Q e o L H q) ∧
        (ColdVanishes Q e o K x ↔ ∃ n, rc_count Q e o n ∧
          ∀ i V', RadialLe Q e o n i → RetentionAfter Q e o K L (SameRow Q o) i V' →
            SplitBlank Q e o L V' q)) ∧
      ((∀ x, ¬ SameRow Q x o → ColdVanishes Q e o K x) ↔
        ∀ m, ro_positive Q e o m → ∃ n, rc_count Q e o n ∧ ro_less Q e o m n) ∧
      (∀ U' q, SingleBlank Q e o L U' q →
        ∃ z y d, BlankOn Q e o L U' q z ∧ U' y ∧ L y z o ∧ K y y d ∧
          ∀ a, U' a → ¬ SameRow Q a d) ∧
      rc_count Q e o e ∧ ¬ SameRow Q e o ∧
      ¬ ColdVanishes Q e o K o ∧ ColdVanishes Q e o K e ∧
      ∃ q v, hs_read Q e o true e e e o q v ∧ SplitBlank Q e o L H q
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro H E result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨s,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have fixedAt {A B : X → X → X → Prop} (_ : rax_solution Q e A B) :=
    thermal_reached_fixed w A B
  obtain ⟨start,fixed⟩ := fixedAt sol
  obtain ⟨cubes,axis,labels,opposite,inside,echo⟩ := thermal_labels_fixed w k' l' sol
  have close := fun {U' : X → Prop} => thermal_diagonal_closed (U':=U') w ee k' l' two
  have reach := close (U':=H) (fun y d hy kd =>
    (fixed d).mp (.inr (.inl ⟨y,y,hy,hy,kd⟩)))
  have measure := fun x => radial_exists (x:=x) (sign:=true) w
    (fun hit => (compact_positive w hit).2 am_refl)
  have read := fun {x q v} (hx : hs_read Q e o true e x e o q v) =>
    thermal_cold_reached w ee k' l' two hx
  obtain ⟨survive,gone,_⟩ := thermal_survival w k'
  have cold := gone o e ((k' o o e).mpr (ac_unit w (ap_zero w o)).1)
  obtain ⟨q,v,unitRead⟩ := measure e
  refine ⟨start,fixed,fun _ init step => thermal_reached_least init step,
    inside,cubes,labels,opposite,echo,?_,
    fun _ _ _ _ _ ii ss g test => thermal_no_label_copy w axis ii ss g test,
    fun _ cn U' => thermal_retention_exists _ _ U' cn,
    fun _ _ _ nz run => thermal_retention_period nz run,
    fun _ _ step _ _ hit => thermal_blank_advance w ee k' l' two step hit,
    fun _ step => ⟨(close step).1,(close step).2.1⟩,reach.2.1,?_,measure,
    fun _ _ _ hx => read hx,thermal_cold_cofinal w k' two,
    fun _ _ one => thermal_single_growth w ee k' l' two one,
    count_one w,am_one_live w,survive,cold,
    q,v,unitRead,(read unitRead).2.2.1.mp cold⟩
  · obtain ⟨j,je,jf,ef⟩ := thermal_contact_pattern w ee
    exact ⟨j,f,je,jf,ef,fun emitted =>
      ef ((((ac_level w (axis j emitted) am_unit ee).mpr je) f).mp jf)⟩
  intro n V' nz run
  obtain ⟨_,_,u,_,_,t,_,_,_,_,_,_,⟨mr,y,vy,blank⟩,one,_⟩ :=
    thermal_blank_stage w ee k' l' two nz run
  exact ⟨t,(one t).mpr am_refl,(reach.2.2 t u ⟨mr,y,⟨n,V',run,vy⟩,blank⟩).1⟩

#print axioms thermal_saturation_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
