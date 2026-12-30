import RHPolarSelection
import ThermalSeries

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
variable {e o f a b c d h i j m q r t u x y : X}

/-- Read the shell from the two selected faces at every unit. The
    equations specify a scalar row. No counting measure is supplied. -/
theorem thermal_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o f : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := K o o e ∧ L o o e ∧ (∀ S : X → Prop,
      (∀ F : (X → Prop) → Prop, (∀ a, F (SameRow Q a)) →
        (∀ U a, F U → F (fun y => U y ∨ SameRow Q a y)) →
        (∀ U V, F U → (∀ y, U y ↔ V y) → F V) → F S) →
      ∃ x d, S x ∧ K x x d ∧ ∀ y, S y → ¬ SameRow Q d y) ∧
      (∃ k s a b i, ShellRow Q e o K L e k s a b i ∧ ro_positive Q e o i ∧
        ∀ x d, K x x d → ∃ h t c j, ShellRow Q e o K L x h t d c j ∧
          ∀ l, (∃ J, ShellOrders Q e o d c l a b i J) ↔ ResponseShell Q e o L d l) ∧
      (∀ x h t d c j y k s a b i,
        ShellRow Q e o K L x h t d c j → ShellRow Q e o K L y k s a b i →
        ∃ z H T E C J, ShellRow Q e o K L z H T E C J ∧
          am_mul Q e o h k H ∧ am_mul Q e o t s T ∧
          am_mul Q e o d a E ∧ am_mul Q e o c b C ∧ ShellOrders Q e o d c j a b i J ∧
          (∀ p q u, Amplitude Q e o K x o p → Amplitude Q e o K y o q →
            Amplitude Q e o K z o u → am_mul Q e o p q u) ∧
          ∀ q r u, hs_read Q e o true e x e o q t → hs_read Q e o true e y e o r s →
            hs_read Q e o true e z e o u T →
            ∃ v, IntrinsicSum Q q v u ∧ am_mul Q e o t r v ∧
              ∀ l, am_mul Q e o t l v ↔ SameRow Q l r) ∧
      (∀ a b, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q a o → ¬ SameRow Q b o →
        ∀ x, ¬ SameRow Q x o →
          (∃ y q R S V, WeightedStep Q e o K L a b x y q R S V) ∧
          ∀ y q R S V, WeightedStep Q e o K L a b x y q R S V →
            (ro_positive Q e o q ∧ ro_positive Q e o S ∧ ro_positive Q e o V ∧
             IntrinsicSum Q S V R ∧ am_mul Q e o R q V ∧
             (ro_less Q e o R e ↔ AmplitudeDecay Q e o K L a b) ∧
             ∃ E J u W A B, K y y E ∧ ResponseShell Q e o L E J ∧ Amplitude Q e o K y o u ∧
               rpow_at Q e o V b W ∧ rpow_at Q e o J b A ∧ rpow_at Q e o u a B ∧ am_mul Q e o A B W) ∧
            (AmplitudeDecay Q e o K L a b ↔
              ∃ B Z, ro_positive Q e o B ∧ ro_positive Q e o Z ∧ StepBalance Q e o q R S V B Z) ∧
            ∀ B Z, ro_positive Q e o B → ro_positive Q e o Z → StepBalance Q e o q R S V B Z →
              (∀ b' z, StepBalance Q e o q R S V b' z ↔ SameRow Q b' B ∧ SameRow Q z Z) ∧
              ∃ r s g m, IntrinsicSum Q R r e ∧ IntrinsicSum Q S s e ∧
                ro_positive Q e o r ∧ ro_positive Q e o s ∧
                am_mul Q e o r s g ∧ am_mul Q e o g Z m ∧ am_mul Q e o V q m) ∧
      (∀ a b x y q R S V, ¬ SameRow Q a o → ¬ SameRow Q b o → ¬ SameRow Q x o →
          WeightedStep Q e o K L a b x y q R S V →
          (∀ n r s W, rpow_at Q e o R n r → rpow_at Q e o S n s → IntrinsicSum Q s W r →
            ro_real_square Q e o W ∧ (¬ SameRow Q n o → ro_positive Q e o W) ∧
            ∃ d z E J u A B C, K y y d ∧ K z z E ∧ rpow_at Q e o d n E ∧
              ResponseShell Q e o L E J ∧ Amplitude Q e o K z o u ∧
              rpow_at Q e o W b A ∧ rpow_at Q e o J b B ∧ rpow_at Q e o u a C ∧
              am_mul Q e o B C A) ∧
          ∀ n, rc_count Q e o n → (∃ A, ShellSum Q e o q R S n A) ∧
            ∀ A, ShellSum Q e o q R S n A → ro_real_square Q e o A ∧
              ∀ B Z, ro_positive Q e o B → ro_positive Q e o Z → StepBalance Q e o q R S V B Z →
                (∃ H, ShellGap Q e o R S B Z n H ∧ ro_positive Q e o H ∧ IntrinsicSum Q A H Z) ∧
                ro_less Q e o A Z ∧ ∀ U, ShellSum Q e o q R S n U → SameRow Q U A) ∧
      (∀ x d t, K x x d → IntrinsicSum Q e e t →
        (ColdVanishes Q e o K x ↔ ∃ k h, rpow_at Q e o d k h ∧ ro_less Q e o t h)) ∧
      (¬ ColdVanishes Q e o K o ∧ (∀ y x, K y y x → ColdVanishes Q e o K x) ∧
        ¬ ∃ S : X → Prop, (∃ x, S x) ∧ (∀ x, S x → ¬ ColdVanishes Q e o K x) ∧
          ∀ x, S x → ∃ y, K x x y ∧ S y) ∧
      (∀ x a b m, rc_count Q e o a → rc_count Q e o b → ro_positive Q e o m →
        ∃ p v u s, Amplitude Q e o K x o p ∧ rpow_at Q e o m b v ∧
          rpow_at Q e o p a u ∧ am_mul Q e o v u s ∧ ro_positive Q e o s) ∧
      (∀ a b, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
        ∃ m p v u s, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Amplitude Q e o K e o p ∧
          rpow_at Q e o m b v ∧ rpow_at Q e o p a u ∧ am_mul Q e o v u s ∧
          ¬ ro_less Q e o s e) ∧
      (∀ m, rc_count Q e o m → ¬ SameRow Q m o →
        ∃ k n, IntrinsicSum Q m e k ∧ IntrinsicSum Q k k n ∧ rc_count Q e o n ∧
        ∀ b, rc_count Q e o b → ¬ SameRow Q b o →
        ∃ c, am_mul Q e o n b c ∧ (∃ a, rc_count Q e o a ∧ ro_less Q e o c a) ∧
        ∀ a, rc_count Q e o a → ∀ y x, K y y x →
          (∃ d j p z v u s, K x x d ∧ ResponseShell Q e o L d j ∧
            Amplitude Q e o K x o p ∧ am_mul Q e o m j z ∧ rpow_at Q e o z b v ∧
            rpow_at Q e o p a u ∧ am_mul Q e o v u s) ∧
          ∀ d j p z v u s, K x x d → ResponseShell Q e o L d j →
            Amplitude Q e o K x o p → am_mul Q e o m j z → rpow_at Q e o z b v →
            rpow_at Q e o p a u → am_mul Q e o v u s →
            ro_positive Q e o s ∧ (ro_less Q e o c a → ro_less Q e o s e)) ∧
      (∀ a b, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q a o → ¬ SameRow Q b o →
        ∃ t h B, ro_positive Q e o t ∧ am_mul Q e o a t b ∧
          (∀ v, am_mul Q e o a v b ↔ SameRow Q v t) ∧
          IntrinsicSum Q t t h ∧ IntrinsicSum Q b b B ∧
          (AmplitudeDecay Q e o K L a b ↔ ro_less Q e o B a) ∧
          (AmplitudeDecay Q e o K L a b ↔ ro_less Q e o h e)) ∧
      (∀ a b m n, rc_count Q e o a → rc_count Q e o b →
        ro_positive Q e o m → ro_positive Q e o n →
        ∃ y x d j p z v u s, K y y x ∧ K x x d ∧ ResponseShell Q e o L d j ∧
          Amplitude Q e o K x o p ∧ ro_less Q e o n d ∧ am_mul Q e o m j z ∧
          rpow_at Q e o z b v ∧ rpow_at Q e o p a u ∧ am_mul Q e o v u s ∧
          ro_positive Q e o s) ∧
      (∃ A B, IntrinsicSum Q e e A ∧ IntrinsicSum Q A e B ∧
        rc_count Q e o e ∧ rc_count Q e o A ∧ rc_count Q e o B ∧
        ¬ SameRow Q A o ∧ ¬ SameRow Q B o ∧
        ¬ AmplitudeDecay Q e o K L A e ∧ AmplitudeDecay Q e o K L B e) ∧
      ∀ x, ∃ d r h c q t m j y,
      ap_value Q e o x x r ∧ IntrinsicSum Q e r h ∧
      am_mul Q e o h h c ∧ am_mul Q e o h c d ∧ K x x d ∧
      hs_read Q e o true e x e o q t ∧ IntrinsicSum Q q t e ∧
      am_mul Q e o h t e ∧ hs_cube Q e o t m ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
      ro_positive Q e o m ∧ am_mul Q e o d m e ∧
      rball Q e o y ∧ ap_value Q e o y y q ∧ hs_pair Q e o false e y e y t ∧
      L y y d ∧ PlaneDet Q e o f (ChartMetric Q e o false y y) d ∧
      am_mul Q e o c r j ∧ IntrinsicSum Q c j d ∧
      am_mul Q e o d q j ∧ am_mul Q e o m j q ∧
      ro_real_square Q e o j ∧ ro_less Q e o j d ∧
      (SameRow Q j o ↔ SameRow Q x o) ∧
      (∀ u, (IntrinsicSum Q c u d ↔ SameRow Q u j) ∧
        (am_mul Q e o m u q ↔ SameRow Q u j)) ∧
      (∃ s g, ap_value Q e o d d s ∧ ro_less Q e o r s ∧
        IntrinsicSum Q h g s ∧ ro_real_square Q e o g ∧
        (SameRow Q g o ↔ SameRow Q x o)) ∧
      (∃ p, IntrinsicSum Q h p c ∧ am_mul Q e o h p j ∧
        (∀ z u, L z z d → ap_value Q e o u u e → ap_value Q e o u z o →
          TangentPair Q e o false z z z z p ∧ TangentPair Q e o false z z u u h ∧
          ∀ s, CurvatureTensor Q e o false z z z z u u s ↔ IntrinsicSum Q j s o) ∧
        ∀ b, ResponseShell Q e o L d b ↔ SameRow Q b j) ∧
      ∀ a, K a a x →
        ((∃ i, IntrinsicSum Q t i q ∧ ro_real_square Q e o i) ∧
          (SameRow Q t q ↔ SameRow Q a o)) ∧
        ((∃ i, IntrinsicSum Q c i j ∧ ro_real_square Q e o i) ∧
          (SameRow Q c j ↔ SameRow Q a o))
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,f,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have oo := ac_unit w (ap_zero w o)
  refine ⟨(k' _ _ _).mpr oo.1,(l' _ _ _).mpr oo.2,thermal_escape w k',
    thermal_calibrate w k' l',fun _ _ _ _ _ _ _ _ _ _ _ _ => thermal_step w k' l',
    thermal_mesh w k' l',thermal_series w k' l',fun _ _ _ => thermal_cold_iff w k',thermal_survival w k',
    fun x _ _ _ => thermal_finite w k' x,fun _ _ => thermal_countergain w k',
    thermal_shell_cold w k' l',fun _ _ => thermal_temperature w k' l',fun _ _ _ _ => thermal_samples w k' l',?_,?_⟩
  · obtain ⟨A,two⟩ := (an_group w).reversible.toProbeSum.total e e
    obtain ⟨B,three⟩ := (an_group w).reversible.toProbeSum.total A e
    have one := count_one w
    have ca := count_add w one one two
    have cb := count_add w ca one three
    have na := roc_live w one two
    have nb := roc_live w ca three
    obtain ⟨_,_,a,_,_,_,_,aa,ta,_⟩ := thermal_temperature w k' l' ca one na (am_one_live w)
    obtain ⟨_,_,b,_,_,_,_,bb,tb,_⟩ := thermal_temperature w k' l' cb one nb (am_one_live w)
    exact ⟨A,B,two,three,one,ca,cb,na,nb,fun ok => ro_strict w (ta.mp ok) ((an_group w).single aa two),
      tb.mpr (ro_lt_rows w (roc_next w three) ((an_group w).single two bb) am_refl)⟩
  intro x
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
  exact ⟨d,thermal_reading w k' l' kd⟩

/-- Every relation satisfying the datum contains the first positive
    shell and both sides of the balance threshold. -/
theorem thermal_witness (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    ∃ (e o : X) (K L : X → X → X → Prop)
      (y c d q t m j A B : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e A ∧ IntrinsicSum Q A e B ∧
      ¬ AmplitudeDecay Q e o K L A e ∧ AmplitudeDecay Q e o K L B e ∧
      ¬ ColdVanishes Q e o K o ∧ ColdVanishes Q e o K e ∧
      (∃ y q R S V, WeightedStep Q e o K L A e e y q R S V ∧
        ¬ ∃ b z, ro_positive Q e o b ∧ ro_positive Q e o z ∧ StepBalance Q e o q R S V b z) ∧
      (∃ y q R S V b z, WeightedStep Q e o K L B e e y q R S V ∧
        ro_positive Q e o b ∧ ro_positive Q e o z ∧ StepBalance Q e o q R S V b z ∧
        ∃ U H, ShellSum Q e o q R S A U ∧ ShellGap Q e o R S b z A H ∧
          ro_positive Q e o H ∧ IntrinsicSum Q U H z) ∧
      K o o e ∧ L o o e ∧ K e e d ∧ L y y d ∧ rball Q e o y ∧
      IntrinsicSum Q q t e ∧ SameRow Q t q ∧ SameRow Q c j ∧
      ro_positive Q e o j ∧ ro_less Q e o j d ∧ IntrinsicSum Q c j d ∧
      am_mul Q e o d m e ∧ am_mul Q e o m j q := by
  obtain ⟨⟨e,ee⟩,all⟩ := thermal_return given
  obtain ⟨o,_,K,L,origin,pair,⟨ko,lo,_,_,_,mesh,series,_,⟨alive,gone,_⟩,_,_,_,_,_,
    ⟨A,B,two,three,one,ca,cb,na,nb,hot,cool⟩,law⟩,_⟩ := all e ee
  obtain ⟨d,_,_,c,q,t,m,j,y,_,_,_,_,compact,_,qt,_,_,_,_,_,dm,ball,_,_,
    partner,_,_,cj,_,mj,sq,lt,zero,_,_,_,half⟩ := law e
  obtain ⟨⟨_,tq⟩,⟨_,same⟩⟩ := half o ko
  have live : ¬ SameRow Q e o := fun z => origin e ((z e).mp ee)
  obtain ⟨⟨x₁,q₁,R₁,S₁,V₁,s₁⟩,all₁⟩ := mesh A e ca one na live e live
  obtain ⟨⟨x₂,q₂,R₂,S₂,V₂,s₂⟩,all₂⟩ := mesh B e cb one nb live e live
  have fail := (all₁ _ _ _ _ _ s₁).2.1.mpr
  obtain ⟨b,z,pb,pz,ok⟩ := (all₂ _ _ _ _ _ s₂).2.1.mp cool
  obtain ⟨⟨U,su⟩,finites⟩ := (series B e e _ _ _ _ _ nb live live s₂).2 A ca
  obtain ⟨H,gap,ph,uh⟩ := ((finites U su).2 b z pb pz ok).1
  exact ⟨e,o,K,L,y,c,d,q,t,m,j,A,B,ee,origin,pair,two,three,hot,cool,alive,gone o e ko,
    ⟨x₁,q₁,R₁,S₁,V₁,s₁,fun h => hot (fail h)⟩,⟨x₂,q₂,R₂,S₂,V₂,b,z,s₂,pb,pz,ok,U,H,su,gap,ph,uh⟩,
    ko,lo,compact,partner,ball,
    qt,tq.mpr am_refl,same.mpr am_refl,
    ⟨sq,fun z => live (zero.mp z)⟩,lt,cj,dm,mj⟩

#print axioms thermal_return
#print axioms thermal_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
