import RHPolarSelection
import ThermalBlankRatios
import ThermalBlankLater
import ThermalBlankCut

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

/-- The single blank on the full partner table selects both ratios
    through the two complementary readings. The same observed rows
    detect the cutoff for the sum with a trial count ratio. -/
theorem thermal_blank_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s u G W, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      IntrinsicSum Q e u o ∧ am_mul Q e o s G u ∧ am_mul Q e o r W u ∧
      rc_count Q e o e ∧ ¬ SameRow Q e o ∧
      (∀ n, rc_count Q e o n → ∀ U', ∃ V', RetentionAfter Q e o K L U' n V') ∧
      ∀ n V', ¬ SameRow Q n o → RetentionAfter Q e o K L (SameRow Q o) n V' →
        ∃ D m y p x t a T S v, RadiusPeak Q e o V' D m ∧ am_mul Q e o m p e ∧
          NearestContact Q e o V' y p ∧ RadialCell Q e o x t p ∧
          BlankOn Q e o L V' t y ∧ (∀ q, SingleBlank Q e o L V' q ↔ SameRow Q q t) ∧
          (∀ h q i, RadialCell Q e o h q i →
            ((¬ ∃ z, BlankOn Q e o L V' q z) ↔ ro_less Q e o q t) ∧
            (SplitBlank Q e o L V' q ↔ ro_less Q e o t q)) ∧
          rc_count Q e o a ∧ am_mul Q e o a T m ∧ am_mul Q e o a S e ∧
          PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
          ro_positive Q e o T ∧ ro_positive Q e o S ∧
          IntrinsicSum Q T T v ∧ IntrinsicSum Q S S t ∧ IntrinsicSum Q v t e ∧
          (SameRow Q S T ↔ SameRow Q m e) ∧ (ro_less Q e o S T ↔ ro_less Q e o e m) ∧
          (∀ Y q, IntrinsicSum Q Y Y q →
            (SingleBlank Q e o L V' q ↔ SameRow Q Y S) ∧
            ∀ j, IntrinsicSum Q q j e → (SingleBlank Q e o L V' j ↔ SameRow Q Y T)) ∧
          (∀ j W', ¬ SameRow Q j o → RetentionAfter Q e o K L V' j W' →
            SplitBlank Q e o L W' t ∧
            ∃ b, SingleBlank Q e o L W' b ∧ ro_less Q e o b t ∧ ¬ ∃ z, BlankOn Q e o L V' b z) ∧
          ∀ c d j, rc_count Q e o c → rc_count Q e o d → ¬ SameRow Q c o →
            ¬ SameRow Q d o → IntrinsicSum Q d d j → ro_less Q e o j c →
            ∃ Y q U H x b, am_mul Q e o c Y d ∧ IntrinsicSum Q Y Y q ∧
              IntrinsicSum Q T Y U ∧ IntrinsicSum Q U U H ∧
              am_mul Q e o a c x ∧ am_mul Q e o x U b ∧
              rc_count Q e o x ∧ rc_count Q e o b ∧ ro_positive Q e o x ∧ ro_positive Q e o b ∧
              ((¬ ∃ z, BlankOn Q e o L V' q z) ↔ ∃ Z, ShellTotal Q e o K L x b G W Z) ∧
              (SingleBlank Q e o L V' q ↔ SameRow Q H e) ∧
              (SplitBlank Q e o L V' q ↔ ro_less Q e o e H) ∧
              (SplitBlank Q e o L V' q → ∀ R, ChannelCoverage Q e o K L x b R →
                ChannelWindow Q e o K L x b G W R → ∀ g, ro_positive Q e o g →
                  ∃ A, EmittedLoss Q e o K L x b R A ∧ ro_less Q e o g A)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,s,_,_,_,_,_,u,G,W,two,three,_,_,_,_,_,_,_,_,_,eu,sg,rw,_⟩ :=
    thermal_raw_pair w k' l'
  refine ⟨r,s,u,G,W,two,three,eu,sg,rw,count_one w,am_one_live w,
    fun _ cn U' => thermal_retention_exists _ _ U' cn,?_⟩
  intro n V' nz run
  obtain ⟨d,m,y,p,x,t,cm,nm,top,mp,near,first,blank,one,counts⟩ :=
    thermal_blank_stage w ee k' l' two nz run
  obtain ⟨a,T,S,v,ca,atm,ase,fit,close,pt,ps,tt,ss,vt,eq,lt,pick⟩ :=
    thermal_blank_ratios w k' l' two three cm nm mp first one
  exact ⟨d,m,y,p,x,t,a,T,S,v,top,mp,near,first,blank,one,counts,ca,atm,ase,
    fit,close,pt,ps,tt,ss,vt,eq,lt,pick,
    fun _ _ nj next => thermal_blank_later w ee k' l' two nz run top mp first
      (fun _ _ _ cell => (counts _ _ _ cell).1.mpr) nj next,
    fun _ _ _ cc cd nc nd dd jc => thermal_blank_cut w k' l' two three eu sg rw
      ca cm nm atm tt vt one counts cc cd nc nd dd jc⟩

#print axioms thermal_blank_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
