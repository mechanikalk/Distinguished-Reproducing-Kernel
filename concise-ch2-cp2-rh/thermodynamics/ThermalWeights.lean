import RHPolarSelection
import ThermalSubdivision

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

/-- The very first output realizes positive increments before
    weighting and at the counts (3,1) in the same tables. -/
theorem thermal_weight_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u) :
    ∃ d c j A F y q R S V U W G N,
      WeightedStep Q e o K L o e e e q d c j ∧ StepLoss Q e o d c Y B A F ∧
      ro_positive Q e o A ∧ ro_positive Q e o F ∧
      (∃ q', WeightedStep Q e o K L s e e y q' R S V) ∧ StepLoss Q e o R S U W G N ∧
      ro_positive Q e o G ∧ ro_positive Q e o N := by
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 e
  obtain ⟨_,_,c,j,row,_⟩ := thermal_probe w k' l' kd
  obtain ⟨q,A,F,step,loss,_,_,live,_⟩ := thermal_raw_shell w k' l' two three eu sy rb row
  obtain ⟨pa,pf⟩ := live (am_one_live w)
  have cs := rc_succ (rc_succ (count_one w) two) three
  obtain ⟨_,_,_,_,_,_,_,_,U,W,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,make,sign⟩ :=
    thermal_weight_pair w k' l' cs (count_one w) (am_one_live w) two (roc_next w three)
  obtain ⟨y,z,R,S,V,weighted⟩ := make e
  obtain ⟨G,N,loss',_,good,_⟩ := sign e y z R S V weighted
  obtain ⟨pg,pn⟩ := good (am_one_live w)
  exact ⟨d,c,j,A,F,y,q,R,S,V,U,W,G,N,step,loss,pa,pf,⟨z,weighted⟩,loss',pg,pn⟩

/-- All weights in this comparison are derived from the same input.
    Unweighted intervals, their transport and the positive weighted
    readings are evaluated in the same pair of selected tables. -/
theorem thermal_weights (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := K o o e ∧ ¬ SameRow Q e o ∧
      (∀ x, ∃ h t d c j, ShellRow Q e o K L x h t d c j) ∧
      (∀ x h t d c j y k v a b i, ShellRow Q e o K L x h t d c j →
        ShellRow Q e o K L y k v a b i →
        ∃ z H T E C J, ShellRow Q e o K L z H T E C J ∧
          am_mul Q e o d a E ∧ am_mul Q e o c b C ∧
          ∀ Y B A F p q, StepLoss Q e o d c Y B A F → StepLoss Q e o a b Y B p q →
            ∃ G N m n l g, am_mul Q e o d p m ∧ am_mul Q e o j q n ∧ am_mul Q e o c q l ∧
              IntrinsicSum Q m n g ∧ IntrinsicSum Q A g G ∧ IntrinsicSum Q F l N ∧
              StepLoss Q e o E C Y B G N) ∧
      (∀ a b p, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
        IntrinsicSum Q b b p → ro_less Q e o p a →
        ∃ r s n j m i k l Y B, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
          am_mul Q e o s a i ∧ IntrinsicSum Q b b n ∧ IntrinsicSum Q n n j ∧
          IntrinsicSum Q j n m ∧ WidthUnits Q e o e n n ∧
          WidthLoss Q e o e i m k ∧ WidthLoss Q e o e i j l ∧
          IntrinsicSum Q m k i ∧ IntrinsicSum Q j l i ∧ IntrinsicSum Q k n l ∧
          ro_positive Q e o Y ∧ ro_positive Q e o B ∧ am_mul Q e o k Y n ∧ am_mul Q e o l B n ∧
          (∀ y b', (∀ x z q R S V, WeightedStep Q e o K L a b x z q R S V →
            WidthMatch Q e o k l n y b' R S V) ↔ SameRow Q y Y ∧ SameRow Q b' B) ∧
          (∀ x, ∃ y q R S V, WeightedStep Q e o K L a b x y q R S V) ∧
          ∀ x y q R S V, WeightedStep Q e o K L a b x y q R S V →
            ∃ A F, StepLoss Q e o R S Y B A F ∧
              (SameRow Q x o → SameRow Q A o ∧ SameRow Q F o) ∧
              (¬ SameRow Q x o → ro_positive Q e o A ∧ ro_positive Q e o F) ∧
              WidthExchange Q e o k l n S V A F ∧
              ∀ c d, WidthExchange Q e o k l n S V c d → SameRow Q c A ∧ SameRow Q d F) ∧
      ∃ r s j m i k l u Y B, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
        SameRow Q i o ∧ IntrinsicSum Q r r j ∧ IntrinsicSum Q j r m ∧
        WidthUnits Q e o e r r ∧ WidthLoss Q e o e i m k ∧ WidthLoss Q e o e i j l ∧
        IntrinsicSum Q k r l ∧ am_mul Q e o k Y r ∧ am_mul Q e o l B r ∧
        IntrinsicSum Q e u o ∧ am_mul Q e o s Y u ∧ am_mul Q e o r B u ∧
        (∀ y b, (∀ x z q R S V, WeightedStep Q e o K L o e x z q R S V →
          WidthMatch Q e o k l r y b R S V) ↔ SameRow Q y Y ∧ SameRow Q b B) ∧
        (∀ x h v d c j, ShellRow Q e o K L x h v d c j →
          ∃ q A F, WeightedStep Q e o K L o e x x q d c j ∧ StepLoss Q e o d c Y B A F ∧
            (∀ a b, StepLoss Q e o d c Y B a b → SameRow Q a A ∧ SameRow Q b F) ∧
            (SameRow Q x o → SameRow Q A o ∧ SameRow Q F o) ∧
            (¬ SameRow Q x o → ro_positive Q e o A ∧ ro_positive Q e o F) ∧
            ∃ t p g b z i W, ap_value Q e o x x t ∧ IntrinsicSum Q e t h ∧
              am_mul Q e o r F p ∧ IntrinsicSum Q e p c ∧ am_mul Q e o s A g ∧
              IntrinsicSum Q F g j ∧ IntrinsicSum Q h e b ∧ IntrinsicSum Q h b z ∧
              am_mul Q e o b t p ∧ am_mul Q e o t t i ∧
              am_mul Q e o z i W ∧ am_mul Q e o r g W) ∧
        (∀ x h v d c j A F, ShellRow Q e o K L x h v d c j → StepLoss Q e o d c Y B A F →
          WidthExchange Q e o k l r c j A F ∧
          ∀ a b, WidthExchange Q e o k l r c j a b → SameRow Q a A ∧ SameRow Q b F) ∧
        (∀ x h t d c j z H T E C J A F G N, ShellRow Q e o K L x h t d c j →
          ShellRow Q e o K L z H T E C J → StepLoss Q e o d c Y B A F →
          StepLoss Q e o E C Y B G N →
          (SameRow Q h H → SameRow Q A G ∧ SameRow Q F N) ∧
          (ro_less Q e o h H →
            ∃ y k v a b i p q m n l g, ShellRow Q e o K L y k v a b i ∧ ¬ SameRow Q y o ∧
              am_mul Q e o h k H ∧ StepLoss Q e o a b Y B p q ∧
              am_mul Q e o d p m ∧ am_mul Q e o j q n ∧ am_mul Q e o c q l ∧
              IntrinsicSum Q m n g ∧ IntrinsicSum Q A g G ∧ IntrinsicSum Q F l N ∧
              ro_positive Q e o g ∧ ro_positive Q e o l)) ∧
        (∀ x h t d c j z H T E C J A F G N, ShellRow Q e o K L x h t d c j →
          ShellRow Q e o K L z H T E C J → StepLoss Q e o d c Y B A F →
          StepLoss Q e o E C Y B G N → ro_less Q e o h H →
          (∃ g, ro_positive Q e o g ∧ ShellWeight Q e o K L Y B h d j H g ∧
            ∀ g', ShellWeight Q e o K L Y B h d j H g' ↔ SameRow Q g' g) ∧
          ∀ g, ShellWeight Q e o K L Y B h d j H g ↔ IntrinsicSum Q A g G) ∧
        (∀ x h t d c j y k v a b i z H T E C J p q,
          ShellRow Q e o K L x h t d c j → ShellRow Q e o K L y k v a b i →
          ShellRow Q e o K L z H T E C J → ro_less Q e o h k → ro_less Q e o k H →
          ShellWeight Q e o K L Y B h d j k p → ShellWeight Q e o K L Y B k a i H q →
          ∀ g, ShellWeight Q e o K L Y B h d j H g ↔ IntrinsicSum Q p q g) ∧
        (∃ h t d c j z H T E C J p q g, ShellRow Q e o K L o e e e e o ∧
          ShellRow Q e o K L e h t d c j ∧ ShellRow Q e o K L z H T E C J ∧
          am_mul Q e o h h H ∧ ro_less Q e o e h ∧ ro_less Q e o h H ∧
          ShellWeight Q e o K L Y B e e o h p ∧ ShellWeight Q e o K L Y B h d j H q ∧
          ShellWeight Q e o K L Y B e e o H g ∧ ro_positive Q e o p ∧ ro_positive Q e o q ∧
          ro_positive Q e o g ∧ IntrinsicSum Q p q g) ∧
        (∀ a b x y q R S V, WeightedStep Q e o K L a b x y q R S V →
          ∃ H T E C J p v A F g, ShellRow Q e o K L y H T E C J ∧
            Amplitude Q e o K x o p ∧ rpow_at Q e o p a v ∧
            am_mul Q e o v E R ∧ am_mul Q e o v C S ∧ am_mul Q e o v J V ∧
            StepLoss Q e o E C Y B A F ∧ am_mul Q e o s A g ∧ IntrinsicSum Q F g J) ∧
        ∃ d c j A F y q R S V U W G N,
          WeightedStep Q e o K L o e e e q d c j ∧ StepLoss Q e o d c Y B A F ∧
          ro_positive Q e o A ∧ ro_positive Q e o F ∧
          (∃ q', WeightedStep Q e o K L s e e y q' R S V) ∧ StepLoss Q e o R S U W G N ∧
          ro_positive Q e o G ∧ ro_positive Q e o N
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,s,j,m,i,k,l,u,Y,B,two,three,io,rr,jr,wr,wk,wl,kr,ky,lb,eu,sy,rb,only⟩ :=
    thermal_raw_pair w k' l'
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  refine ⟨(k' o o e).mpr (ac_unit w (ap_zero w o)).1,am_one_live w,?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ p q => thermal_raw_join w k' l' p q,
    fun _ _ _ ca cb nb bb low => thermal_weight_pair w k' l' ca cb nb bb low,
    r,s,j,m,i,k,l,u,Y,B,two,three,io,rr,jr,wr,wk,wl,kr,ky,lb,eu,sy,rb,only,
    fun _ _ _ _ _ _ row => thermal_raw_shell w k' l' two three eu sy rb row,
    fun _ _ _ _ _ _ _ _ row loss => thermal_exchange_test w pr
      (thermal_coefficients w k' l' row).2.2.2 kr ky lb loss,?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => thermal_weight_iff w k' l' two three eu sy rb,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => thermal_subdivision w k' l' two three eu sy rb,
    thermal_first_cut w k' l' two three eu sy rb,
    fun _ _ _ _ _ _ _ _ step => thermal_same_transfer w k' l' two three eu sy rb step,
    thermal_weight_example w k' l' two three eu sy rb⟩
  · intro x
    obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
    obtain ⟨h,t,c,j',row,_⟩ := thermal_probe w k' l' kd
    exact ⟨h,t,d,c,j',row⟩
  intro x h t d c j' z H T E C J A F G N row row' first last
  exact ⟨thermal_same_shell w k' l' row row' first last,
    thermal_interval w k' l' two three eu sy rb row row' first last⟩

#print axioms thermal_weight_example
#print axioms thermal_weights
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
