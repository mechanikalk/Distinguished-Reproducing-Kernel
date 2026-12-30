import ThermalTallyInterval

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

/-- One observation and its own product fix both corrections
    through composition. Reversing the order extends this comparison
    to every measured shell and selects the interval weight. -/
theorem thermal_tally_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s k l u Y B x p d c j T U V W A F a b,
        IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e s c ∧
        IntrinsicSum Q e u o ∧ am_mul Q e o s Y u ∧ am_mul Q e o r B u ∧
        ap_value Q e o x x e ∧ ShellRow Q e o K L x r p d c j ∧
        am_mul Q e o r r c ∧ am_mul Q e o r c d ∧
        PartitionTally Q e o e T U ∧ PartitionTally Q e o s V W ∧
        ScaleAnchor Q e o s d c j T U V W A F a b ∧
        am_mul Q e o r a e ∧ am_mul Q e o s b a ∧
        ro_positive Q e o a ∧ ro_positive Q e o b ∧ ro_less Q e o e r ∧
        ShellRow Q e o K L o e e e e o ∧
        (∀ t v y z, PartitionTally Q e o e t v → PartitionTally Q e o s y z →
          ScaleAnchor Q e o s d c j t v y z A F a b ∧
          ∀ G N i l', ScaleAnchor Q e o s d c j t v y z G N i l' →
            SameRow Q G A ∧ SameRow Q N F ∧ SameRow Q i a ∧ SameRow Q l' b) ∧
        (∀ y z, (∃ G N i v, ScaleAnchor Q e o s d c j T U V W G N i v ∧ StepLoss Q e o d c y z G N) ↔
          ∀ v w q R S I, WeightedStep Q e o K L o e v w q R S I → WidthMatch Q e o k l r y z R S I) ∧
        (∀ m, ro_real_square Q e o m →
          ∃ y h t E C J, ap_value Q e o y y m ∧ ShellRow Q e o K L y h t E C J) ∧
        (∀ y h t E C J, ShellRow Q e o K L y h t E C J →
          (∃ G N, TallyReading Q e o s d c j T U V W E C J G N ∧
            ∀ i z, TallyReading Q e o s d c j T U V W E C J i z → SameRow Q i G ∧ SameRow Q z N) ∧
          ∀ G N, TallyReading Q e o s d c j T U V W E C J G N ↔ StepLoss Q e o E C Y B G N) ∧
        ∀ y h t E C J z H v E' C' J', ShellRow Q e o K L y h t E C J →
          ShellRow Q e o K L z H v E' C' J' → ro_less Q e o h H →
          (∃ g, ro_positive Q e o g ∧ ShellWeight Q e o K L Y B h E J H g ∧
            ∀ i, ShellWeight Q e o K L Y B h E J H i ↔ SameRow Q i g) ∧
          ∀ g, ShellWeight Q e o K L Y B h E J H g ↔
            ∃ G N I R, TallyReading Q e o s d c j T U V W E C J G N ∧
              TallyReading Q e o s d c j T U V W E' C' J' I R ∧ IntrinsicSum Q G g I
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,s,_,_,_,k,l,u,Y,B,two,three,_,_,_,_,_,_,_,_,_,eu,sy,rb,width⟩ := thermal_raw_pair w kc lp
  obtain ⟨a,b,pa,pb,_,_,ra,sb,_⟩ := thermal_census_shifts w two three
  obtain ⟨x,p,d,c,j,xx,row⟩ := thermal_curve_at w kc lp (ro_unit w).1 two
  obtain ⟨_,rr,rc,cj⟩ := thermal_coefficients w kc lp row
  obtain ⟨es,sc,cd,_⟩ := thermal_scale_unit w two three rr rc
  obtain ⟨_,A,F,_,first,_⟩ := thermal_raw_shell w kc lp two three eu sy rb row
  obtain ⟨T,U,prefixOne⟩ := thermal_projection_totals w (count_one w)
  obtain ⟨V,W,prefixNext⟩ := thermal_projection_totals w (rc_succ (rc_succ (count_one w) two) three)
  have one := (thermal_tally_iff w kc lp).mpr prefixOne
  have next := (thermal_tally_iff w kc lp).mpr prefixNext
  have ref := thermal_scale_anchor_at w kc lp two three eu sy rb ra sb xx row first one next
  refine ⟨r,s,k,l,u,Y,B,x,p,d,c,j,T,U,V,W,A,F,a,b,two,three,es,eu,sy,rb,xx,row,rr,rc,one,next,
    ref,ra,sb,pa,pb,roc_next w two,(thermal_identity w kc lp).1,?_,
    fun y z => (thermal_tally_totals w two three rr rc first ref).trans (width y z).symm,?_,?_,?_⟩
  · intro t v y z base full
    have anchor := thermal_scale_anchor_at w kc lp two three eu sy rb ra sb xx row first base full
    exact ⟨anchor,fun _ _ _ _ test => thermal_scale_anchor_unique w sc cd test anchor⟩
  · intro m nm
    obtain ⟨h,em⟩ := (an_group w).reversible.toProbeSum.total e m
    obtain ⟨y,t,E,C,J,yy,other⟩ := thermal_curve_at w kc lp nm em
    exact ⟨y,h,t,E,C,J,yy,other⟩
  · intro y h t E C J other
    obtain ⟨_,G,N,_,last,single,_⟩ := thermal_raw_shell w kc lp two three eu sy rb other
    have test := fun i z => thermal_tally_reading (x:=i) (y:=z) w two three rr rc cj
      (thermal_coefficients w kc lp other).2.2.2 first last ref
    exact ⟨⟨G,N,(test _ _).mpr last,fun _ _ trial => single _ _ ((test _ _).mp trial)⟩,test⟩
  exact fun _ _ _ _ _ _ _ _ _ _ _ _ left right lt =>
    thermal_tally_interval w kc lp two three eu sy rb rr rc cj first ref left right lt

#print axioms thermal_tally_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
