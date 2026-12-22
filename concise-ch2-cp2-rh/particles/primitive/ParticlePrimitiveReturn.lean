import ParticlePrimitivePin
import ParticlePrimitiveComplete
import ParticlePrimitiveGain
import ParticlePrimitiveResolution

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

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- One scalar output cannot recover the pairing. Every successful
    pair lives in the primitive family and every first output has a
    unique partner direction. The reversed comparisons show exactly
    how a change of phase propagates to the whole action. -/
theorem particle_primitive_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t k H 𝓣,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      (∃ i, Turn Q e o i) ∧ IntrinsicSum Q H H e ∧
      (∀ a b, ProjectionCensus Q e o e a b ↔ SameRow Q a r ∧ SameRow Q b k) ∧
      (∀ c, ReportRectangle Q e o e e c ↔ SameRow Q c k) ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o ∧
      (∀ x, ∃ n q s z, ap_value Q e o x x n ∧ hs_read Q e o true e x e o q s ∧
        OperatorRead Q e o K 𝓣 x z) ∧
      (VariableAtom Q e o K L (PowerSpace Q e o K e) ∧
        ¬ ProductMember Q e o K L (PowerSpace Q e o K e)) ∧
      (∀ F', (OperatorGain Q e o 𝓣 H F' ↔ PowerSpace Q e o K e F') ∧
        (PowerSpace Q e o K e F' ↔ ∃ u, ∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
        (∀ u v, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
          (∀ x a, F' x a ↔ ap_value Q e o x v a) → SameRow Q u v)) ∧
      (¬ ∃ F', OutputRows Q F' ∧ ∀ x y a b, F' x a → F' y b →
        ∃ c z, am_star Q e o b c ∧ am_mul Q e o a c z ∧ ap_value Q e o x y z) ∧
      (∃ F' G', PairResolution Q e o F' G') ∧
      (∀ F' G', (PairResolution Q e o F' G' ↔
        ∃ u v, PlaneFrame Q e o e u v ∧
        (∀ x a, F' x a ↔ ap_value Q e o x u a) ∧ (∀ x a, G' x a ↔ ap_value Q e o x v a)) ∧
        (∀ i j, PlaneFrame Q e o e i j →
          (PairResolution Q e o F' G' ↔ hs_isometry K (JointReading Q e o i j F' G')) ∧
          (PairResolution Q e o F' G' ↔ hs_isometry L (JointReading Q e o i j F' G'))) ∧
        (PairResolution Q e o F' G' →
          OperatorGain Q e o 𝓣 H F' ∧ OperatorGain Q e o 𝓣 H G' ∧
          ∃ u v, PlaneFrame Q e o e u v ∧
          F' u e ∧ F' v o ∧ G' u o ∧ G' v e ∧
          (∀ x, F' x o ↔ ∃ a, am_mul Q e o a v x) ∧
          (∀ x, G' x o ↔ ∃ a, am_mul Q e o a u x) ∧
          (¬ ∃ a, ∀ x b c, F' x b → G' x c → am_mul Q e o a b c) ∧
          ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' u v ∧ R' v u ∧
            ∀ x y, R' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))) ∧
      (∀ F', (∃ G', PairResolution Q e o F' G') ↔
        ∃ u, ap_value Q e o u u e ∧ ∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
      (∀ F' u n q s z, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ap_value Q e o u u n → hs_read Q e o true e u e o q s → OperatorRead Q e o K 𝓣 u z →
        ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
        (Critical Q e o s ↔ am_mul Q e o H H z) ∧
        (Critical Q e o s ↔ ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' u e)) ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∀ u G', ap_value Q e o u u e →
        (PairResolution Q e o (fun x a => ap_value Q e o x u a) G' ↔
          ∃ v R', ReverseReading K L R' ∧ (∀ x y, R' x y → K x y e ∧ L x y e) ∧ R' u v ∧
          (∀ x a, G' x a ↔ ap_value Q e o x v a))) ∧
      (∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e) ∧
      ∀ R', ReverseReading K L R' →
        ((∀ x y, R' x y → K x y e ∧ L x y e) ↔ ∀ x u v, R' x u → R' u v → IntrinsicSum Q x v o) ∧
        ((∀ {x y z u v p}, R' x u → R' y v → R' z p →
          IntrinsicSum Q x y z → IntrinsicSum Q u v p) ∧
        (∀ {x y u v a b}, R' x u → R' y v → am_star Q e o a b →
          am_mul Q e o a x y → am_mul Q e o b u v)) ∧
        (∀ i x y u v p, Turn Q e o i → R' x u → R' y v →
          am_mul Q e o i x y → am_mul Q e o i u p → IntrinsicSum Q p v o) ∧
        ((∀ x y, R' x y → K x y e ∧ L x y e) →
          (∀ x y u v a b, R' x u → R' y v → ap_value Q e o x v a →
            ap_value Q e o y u b → IntrinsicSum Q a b o) ∧
          (∀ x u v p q, R' x u → R' u v → R' v p → R' p q →
            SameRow Q q x ∧ (SameRow Q v x ↔ SameRow Q x o)) ∧
          (∀ S', ReverseReading K L S' → (∀ x y, S' x y → K x y e ∧ L x y e) →
            ∃ a, NormAt Q e o a e ∧
              (∀ x y z, R' x y → S' x z → am_mul Q e o a y z) ∧
              ∀ b, (∀ x y z, R' x y → S' x z → am_mul Q e o b y z) → SameRow Q b a) ∧
          ∀ a, NormAt Q e o a e →
            ∃ S', ReverseReading K L S' ∧ (∀ x y, S' x y → K x y e ∧ L x y e) ∧
              ∀ x y, S' x y ↔ ∃ z, R' x z ∧ am_mul Q e o a z y)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  have ct := rc_succ (rc_succ (count_one w) two) three
  have nt := roc_live w (rc_succ (count_one w) two) three
  obtain ⟨h,_,_,_,third,_⟩ := am_inverse w (am_star_axis w (rc_self w ct)) nt
  obtain ⟨p,twice⟩ := add h h
  obtain ⟨g,neg,_⟩ := (an_group w).inverse e
  obtain ⟨U,rt,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) t
  obtain ⟨_,_,H,_,_,_,_,eRow,critical,_⟩ := particle_transfer_critical w kc lp two three
  have hh := (particle_contrast_critical w eRow.1 eRow.2.1).2.mp critical
  have rh := (particle_order_coordinates w eRow.2.1).2.1
  have rr := (ri_double w two).mpr (az_rotate w three two four)
  obtain ⟨W,hw,_⟩ := (an_group w).inverse H
  have rw := az_diff_axis w rh (am_null w) hw
  have op := particle_weighted_operator w kc lp two three am_unit rh (am_null w) rw
  have select := (particle_contrast_selection w kc lp two three four op third rh rw hh hw).mpr
    (fun _ _ => Iff.rfl)
  have mode := (particle_contrast_mode w kc lp two three four op third twice neg rt rh rw hh hw).mp select
  have basis := particle_primitive_basis w
  have one := (particle_spectrum w kc two three).mpr (.inr (.inl (am_refl (x:=e))))
  obtain ⟨b,⟨v,bb,ve⟩,_,action⟩ :=
    (particle_grade_spectrum w kc lp two three four third twice neg rt mode).1 e one
  have gain := particle_primitive_gain w two hh bb ve action
  obtain ⟨resolution,completes⟩ := particle_resolution_columns w kc lp basis
  refine ⟨r,t,k,H,_,two,three,four,turn_exists w,hh,
    (fun _ _ => thermal_census_shape w (count_one w) two rr),
    (fun _ => particle_rectangle w (count_one w) (count_one w) two two rr),op,select.1,select.2,?_,
    (particle_primitive w kc lp two three four third).mpr (fun _ => Iff.rfl),
    fun F' => ⟨gain F',particle_primitive_label w kc two three,fun _ _ => particle_label_unique w⟩,
    particle_resolution_single w kc lp,
    ⟨fun y a => ap_value Q e o y e a,fun y a => ap_value Q e o y f a,
      (particle_resolution_labels w kc lp).mpr ⟨e,f,basis,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩,
    ?_,fun _ => (completes _).trans (particle_primitive_complete w kc lp basis),?_,
    ?_,fun _ _ uu => (resolution _ _).trans (particle_primitive_partner w kc lp basis uu),
    particle_reverse_exists w kc lp,?_⟩
  · intro y
    obtain ⟨n,yy,_⟩ := ap_total w y y
    obtain ⟨a,s,_,_,_,_,row⟩ := particle_row_at w kc lp two three yy
    obtain ⟨z,hit⟩ := (particle_operator_read w kc lp two three op (fun _ _ => Iff.rfl) row).1
    exact ⟨n,a,s,z,yy,row.2.1,hit⟩
  · intro F' G'
    have labels := particle_resolution_labels (F':=F') (G':=G') w kc lp
    refine ⟨labels,?_,fun pair =>
      (particle_primitive_joint w kc lp two three gain basis).2.2 ((resolution _ _).mp pair)⟩
    intro i j frame
    have joint := particle_primitive_joint (F':=F') (G':=G') w kc lp two three gain frame
    have eq := labels.trans joint.2.1.symm
    exact ⟨eq,eq.trans joint.1⟩
  · intro F' u n a s z label uu read hit
    obtain ⟨crit,orbit⟩ := particle_primitive_critical w kc lp basis label uu read
    obtain ⟨c,hc,zc⟩ := (particle_contrast_diagonal w kc lp two three rh rw hh hw op
      (fun _ _ => Iff.rfl) read z).mp hit
    exact ⟨(completes _).trans crit,particle_contrast_square w two hh uu read hc zc,orbit⟩
  · intro F' u label
    obtain ⟨n,a,s,m,B,C,D,row,mirror,_,d,ad,graph⟩ := particle_calibration w kc lp two three u
    have crit := (particle_primitive_critical w kc lp basis label row.1 row.2.1).1
    have eq := (completes _).trans crit
    exact ⟨n,a,s,m,B,C,D,d,row,ad,eq.trans mirror.symm,eq.trans graph⟩
  intro R' rev
  refine ⟨particle_reverse_square w kc lp rev,particle_reverse_linear w kc lp rev,
    particle_reverse_turn w kc lp rev,?_⟩
  intro cells
  exact ⟨particle_reverse_skew w kc lp rev cells,particle_reverse_cycle w kc lp rev cells,
    fun _ other hits => particle_reverse_global w kc lp rev cells other hits,
    fun _ unit => particle_reverse_phase w kc lp rev cells unit⟩

#print axioms particle_primitive_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
