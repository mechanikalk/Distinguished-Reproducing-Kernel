import RHPolarSelection
import ThermalExact
import ThermalMixedStep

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

/-- Evaluate at three copies of the amplitude and one copy of
    the shell. The products give 3Y = 2, 5B = 2 and 15Z = 4. -/
theorem thermal_three_one (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ n s l Y B Z g t, IntrinsicSum Q e e n ∧ IntrinsicSum Q n e s ∧
      IntrinsicSum Q s n l ∧ ro_positive Q e o Y ∧ ro_positive Q e o B ∧ ro_positive Q e o Z ∧
      IntrinsicSum Q Z B Y ∧ am_mul Q e o s Y n ∧ am_mul Q e o l B n ∧
      am_mul Q e o s l g ∧ am_mul Q e o n n t ∧ am_mul Q e o g Z t ∧
      (∃ y q R S V, WeightedStep Q e o K L s e e y q R S V ∧ ¬ SameRow Q V o) ∧
      (∀ x y q R S V, WeightedStep Q e o K L s e x y q R S V →
        WidthMatch Q e o s l n Y B R S V) := by
  obtain ⟨v,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨s,ve⟩ := (an_group w).reversible.toProbeSum.total v e
  have one := count_one w
  have three := rc_succ (rc_succ one ee) ve
  obtain ⟨r,u,n,j,m,i,k,l,er,ru,en,_,_,us,un,_,pn,_,_,_,_,_,mk,_,kn,pos,_⟩ :=
    thermal_rates w three one (am_one_live w)
  have ne := (ag_rows w ((an_group w).single en ee) am_refl am_refl).mpr ve
  have ms := ag_distrib w ne un (am_one_right w (ad_axis w us)) us
  have ks := am_trans ((an_group w).cancel mk ms am_refl)
    ((an_group w).single ((ag_rows w ((an_group w).single er ee) am_refl am_refl).mp ru) ve)
  obtain ⟨Y,B,Z,g,t,py,pb,pz,zb,ky,lb,kl,nn,gz,_⟩ :=
    (thermal_totals w pn kn).2.2 (pos.mpr (roc_next w ne))
  have sy := am_move w ky ks am_refl am_refl
  obtain ⟨_,y,q,R,S,V,step,nv,tests⟩ := thermal_all_tests w k' l' three one (am_one_live w) s l n
  exact ⟨n,s,l,Y,B,Z,g,t,en,ne,(ag_rows w ks am_refl am_refl).mp kn,py,pb,pz,zb,sy,lb,
    am_move w kl ks am_refl am_refl,nn,gz,⟨y,q,R,S,V,step,nv⟩,(tests Y B).2.mpr ⟨sy,lb⟩⟩

/-- Test the unit coefficient of each transported reading against
    the quadrance coefficient on the same prefix. This statement
    prescribes no sum, time evolution, or admissible temperature. -/
theorem thermal_accumulation (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := K o o e ∧ ¬ SameRow Q e o ∧
      (∃ n s l Y B Z g t, IntrinsicSum Q e e n ∧ IntrinsicSum Q n e s ∧
        IntrinsicSum Q s n l ∧ ro_positive Q e o Y ∧ ro_positive Q e o B ∧ ro_positive Q e o Z ∧
        IntrinsicSum Q Z B Y ∧ am_mul Q e o s Y n ∧ am_mul Q e o l B n ∧
        am_mul Q e o s l g ∧ am_mul Q e o n n t ∧ am_mul Q e o g Z t ∧
        (∃ y q R S V, WeightedStep Q e o K L s e e y q R S V ∧ ¬ SameRow Q V o) ∧
        (∀ x y q R S V, WeightedStep Q e o K L s e x y q R S V →
          WidthMatch Q e o s l n Y B R S V)) ∧
      ∀ a b, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q a o → ¬ SameRow Q b o →
      ∃ r s n j m i k l T h, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
        IntrinsicSum Q b b n ∧ IntrinsicSum Q n n j ∧ IntrinsicSum Q j n m ∧
        am_mul Q e o s a i ∧ am_mul Q e o s n m ∧
        WidthUnits Q e o e n n ∧ WidthLoss Q e o e i m k ∧ WidthLoss Q e o e i j l ∧
        (∀ z, WidthUnits Q e o e n z → SameRow Q z n) ∧
        (∀ z, WidthLoss Q e o e i m z ↔ SameRow Q z k) ∧
        (∀ z, WidthLoss Q e o e i j z ↔ SameRow Q z l) ∧
        IntrinsicSum Q m k i ∧ IntrinsicSum Q j l i ∧ IntrinsicSum Q k n l ∧
        ro_positive Q e o T ∧ am_mul Q e o a T b ∧
        (∀ t, am_mul Q e o a t b ↔ SameRow Q t T) ∧ IntrinsicSum Q T T h ∧
        (ro_less Q e o n a ↔ ro_less Q e o h e) ∧
        (∀ x, ∃ y q R S V, WeightedStep Q e o K L a b x y q R S V) ∧
        (∀ x y q R S V z i j r s v, WeightedStep Q e o K L a b x y q R S V →
          WeightedStep Q e o K L a b z i j r s v →
          (∀ Y B, ∃ A F, StepLoss Q e o R S Y B A F ∧
            ∀ c d, StepLoss Q e o R S Y B c d → SameRow Q c A ∧ SameRow Q d F) ∧
          ∃ w' y' q' t u h d c g, K x x d ∧ K z z c ∧ K w' w' g ∧ am_mul Q e o d c g ∧
            WeightedStep Q e o K L a b w' y' q' t u h ∧
            am_mul Q e o R r t ∧ am_mul Q e o S s u ∧ IntrinsicSum Q u h t ∧
            ∀ Y B A F p l, StepLoss Q e o R S Y B A F → StepLoss Q e o r s Y B p l →
              ∃ C G X₁ X₂ Z₁ H, am_mul Q e o R p X₁ ∧ am_mul Q e o V l X₂ ∧ am_mul Q e o S l Z₁ ∧
                IntrinsicSum Q X₁ X₂ H ∧ IntrinsicSum Q A H C ∧ IntrinsicSum Q F Z₁ G ∧
                StepLoss Q e o t u Y B C G) ∧
        (∀ x y q R S V, WeightedStep Q e o K L a b x y q R S V →
          IntrinsicSum Q S V R ∧ ∃ u T A B C d N k l, ro_positive Q e o u ∧
            rpow_at Q e o u n T ∧ IntrinsicSum Q T q e ∧
            rpow_at Q e o u i A ∧ rpow_at Q e o u j B ∧ rpow_at Q e o u m C ∧
            am_mul Q e o R C A ∧ am_mul Q e o S B A ∧ IntrinsicSum Q u d e ∧
            WidthUnits Q e o u n N ∧ am_mul Q e o d N q ∧
            WidthLoss Q e o u i m k ∧ WidthLoss Q e o u i j l ∧
            (∀ z, WidthUnits Q e o u n z → SameRow Q z N) ∧
            (∀ z, WidthLoss Q e o u i m z ↔ SameRow Q z k) ∧
            (∀ z, WidthLoss Q e o u i j z ↔ SameRow Q z l) ∧
            (∃ g, am_mul Q e o d k g ∧ IntrinsicSum Q A g C) ∧
            (∃ h, am_mul Q e o d l h ∧ IntrinsicSum Q A h B)) ∧
        WeightedStep Q e o K L a b o o o e e o ∧
        (∃ y q R S V, WeightedStep Q e o K L a b e y q R S V ∧ ¬ SameRow Q V o ∧
          ∀ Y B, (WidthMatch Q e o k l n Y B e e o ∧ WidthMatch Q e o k l n Y B R S V ↔
            am_mul Q e o k Y n ∧ am_mul Q e o l B n)) ∧
        let passes := fun Y B => ∀ x y q R S V, WeightedStep Q e o K L a b x y q R S V →
          WidthMatch Q e o k l n Y B R S V
        (∀ Y B, passes Y B ↔ am_mul Q e o k Y n ∧ am_mul Q e o l B n) ∧
        (SameRow Q h e → ∀ Y B, ¬ passes Y B) ∧
        ((∃ Y B, ro_positive Q e o Y ∧ ro_positive Q e o B ∧ passes Y B) ↔ ro_less Q e o h e) ∧
        (ro_less Q e o h e → ∃ Y B Z g t, ro_positive Q e o Y ∧ ro_positive Q e o B ∧
          ro_positive Q e o Z ∧ IntrinsicSum Q Z B Y ∧ passes Y B ∧
          am_mul Q e o k l g ∧ am_mul Q e o n n t ∧ am_mul Q e o g Z t ∧
          ∀ y b z, IntrinsicSum Q z b y →
            (passes y b ↔ SameRow Q y Y ∧ SameRow Q b B ∧ SameRow Q z Z))
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨(k' o o e).mpr (ac_unit w (ap_zero w o)).1,am_one_live w,thermal_three_one w k' l',?_⟩
  intro a b ca cb na nb
  obtain ⟨r,s,n,j,m,i,k,l,two,three,bb,nn,jn,sa,sn,wn,pn,wk,wl,un,uk,ul,mk,jl,kn,pos,zero⟩ :=
    thermal_rates w ca cb nb
  obtain ⟨T,h,pt,prod,single,tt,eq,lt,_⟩ := thermal_ratio_unit w ca cb na nb bb
  obtain ⟨null,y,q,R,S,V,live,nv,tests⟩ := thermal_all_tests w k' l' ca cb nb k l n
  refine ⟨r,s,n,j,m,i,k,l,T,h,two,three,bb,nn,jn,sa,sn,wn,wk,wl,un,uk,ul,mk,jl,kn,
    pt,prod,single,tt,lt,thermal_step_exists w k' l' ca cb,
    fun _ _ _ _ _ _ _ _ _ _ _ _ one two => thermal_mixed_loss w k' l' one two,
    fun _ _ _ _ _ _ step => thermal_profile w k' l' two three bb nn jn sa step,
    null,⟨y,q,R,S,V,live,nv,fun Y B => (tests Y B).1⟩,?_⟩
  intro passes
  obtain ⟨none,iff,solve⟩ := thermal_totals w pn kn
  have cut := pos.trans lt
  refine ⟨fun Y B => (tests Y B).2,?_,?_,?_⟩
  · exact fun he Y B ok => none (zero.mpr (eq.mpr he)) Y (((tests Y B).2.mp ok).1)
  · constructor
    · rintro ⟨Y,B,py,pb,ok⟩
      exact cut.mp (iff.mp ⟨Y,B,py,pb,(tests Y B).2.mp ok⟩)
    intro below
    obtain ⟨Y,B,py,pb,ky,lb⟩ := iff.mpr (cut.mpr below)
    exact ⟨Y,B,py,pb,(tests Y B).2.mpr ⟨ky,lb⟩⟩
  intro below
  obtain ⟨Y,B,Z,g,t,py,pb,pz,zb,ky,lb,kl,nn',gz,only⟩ := solve (cut.mpr below)
  exact ⟨Y,B,Z,g,t,py,pb,pz,zb,(tests Y B).2.mpr ⟨ky,lb⟩,kl,nn',gz,
    fun y b z sum => (tests y b).2.trans (only y b z sum)⟩

#print axioms thermal_three_one
#print axioms thermal_accumulation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
