import ThermalTangentSelect
import ThermalChordSecant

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

/-- Across the full open range of measured ratios, the radii and
    raw entropy reports have a unique supporting slope. Every
    intermediate ratio occurs. On the count ratios the very same
    radius product also measures the emitted shell total. -/
theorem thermal_tangent_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s c g u G₁ G₂, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
        am_mul Q e o r r c ∧ am_mul Q e o s r g ∧
        IntrinsicSum Q e u o ∧ am_mul Q e o s G₁ u ∧ am_mul Q e o r G₂ u ∧
        rc_count Q e o e ∧ (¬ SameRow Q e o) ∧ rc_count Q e o s ∧ ro_less Q e o r s ∧ ro_real_square Q e o o ∧
        (∀ a b n, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
          IntrinsicSum Q b b n → ro_less Q e o n a →
          ∃ T Z x W p q A G N, am_mul Q e o a T b ∧ ro_positive Q e o T ∧
            ShellTotal Q e o K L a b G₁ G₂ Z ∧ ro_positive Q e o Z ∧
            (∀ z, ShellTotal Q e o K L a b G₁ G₂ z ↔ SameRow Q z Z) ∧
            ModeGeometry Q e o K L r s T x W p q A G N ∧ am_mul Q e o g Z G) ∧
        (∀ T, ro_positive Q e o T →
          ((∃ x W p q A G N, ModeGeometry Q e o K L r s T x W p q A G N) ↔
           ∃ t, IntrinsicSum Q T T t ∧ ro_less Q e o t e)) ∧
        ∀ T x W p q A G N, ModeGeometry Q e o K L r s T x W p q A G N →
          ro_positive Q e o T →
          ro_less Q e o o T ∧ ro_less Q e o T e ∧
          EntropyTangent Q e o K L r s c p q A G T ∧
          (∀ v, EntropyTangent Q e o K L r s c p q A G v ↔ SameRow Q v T) ∧
          (∀ a, ro_real_square Q e o a → ro_less Q e o a T →
            ∃ S y z i j B H R, ModeGeometry Q e o K L r s S y z i j B H R ∧
              ro_positive Q e o S ∧ ro_less Q e o a S ∧ ro_less Q e o S T) ∧
          (∀ a, ro_less Q e o T a →
            ∃ S y z i j B H R, ModeGeometry Q e o K L r s S y z i j B H R ∧
              ro_positive Q e o S ∧ ro_less Q e o T S ∧ ro_less Q e o S a) ∧
          ∀ S y z i j B H R, ModeGeometry Q e o K L r s S y z i j B H R →
            ro_positive Q e o S → ro_less Q e o S T →
            ∃ d Y E I U V J l t, IntrinsicSum Q B d A ∧ am_mul Q e o Y H G ∧
              (∀ Z₁ Z₂, am_mul Q e o g Z₁ G → am_mul Q e o g Z₂ H → am_mul Q e o Y Z₂ Z₁) ∧
              IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧ am_mul Q e o T E U ∧
              am_mul Q e o S I V ∧ IntrinsicSum Q V J U ∧ ro_positive Q e o J ∧
              EntropyBand Q e o d Y l t ∧ RawChord Q e o r c q A G j B H J l t ∧
              ro_positive Q e o l ∧ ro_positive Q e o t ∧
              am_mul Q e o T l J ∧ am_mul Q e o S t J ∧
              (∀ J' a b, RawChord Q e o r c q A G j B H J' a b →
                SameRow Q J J' ∧ RadialLe Q e o l b ∧ RadialLe Q e o a t) ∧
              (∀ z, RadialLe Q e o l z → RadialLe Q e o z t →
                ∃ v, am_mul Q e o v z J ∧ RadialLe Q e o S v ∧ RadialLe Q e o v T) ∧
              ∀ v, (∃ z, RadialLe Q e o l z ∧ RadialLe Q e o z t ∧ am_mul Q e o v z J) ↔
                RadialLe Q e o S v ∧ RadialLe Q e o v T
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
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨c,four,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) r
  obtain ⟨g,six,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) r
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  have ce := count_one w
  refine ⟨r,s,c,g,u,G₁,G₂,two,three,four,six,eu,sg,rw,ce,(ro_unit w).2,
    rc_succ (rc_succ ce two) three,roc_next w three,ro_zero,?_,
    fun _ => thermal_ratio_range w kc lp two three,?_⟩
  · intro a b n ca cb nb bn na
    obtain ⟨T,Z,x,W,p,q,A,G,N,atb,pt,tot,pz,only,geo,_,_,gz⟩ :=
      thermal_partition_sample w kc lp two three five six eu sg rw ca cb nb bn na
    exact ⟨T,Z,x,W,p,q,A,G,N,atb,pt,tot,pz,only,geo,gz⟩
  intro T x W p q A G N geo pt
  obtain ⟨below,above⟩ := thermal_ratio_interior w kc lp two three geo pt
  have trial := thermal_tangent_iff w kc lp two three four geo pt
  obtain ⟨t,tt,te⟩ := (thermal_ratio_range w kc lp two three pt).mp ⟨x,W,p,q,A,G,N,geo⟩
  refine ⟨(ro_pos_iff w).mp pt,ro_trans w ⟨T,pt,tt⟩ te,(trial T).mpr am_refl,trial,below,above,?_⟩
  intro S y z i j B H R other pos st
  obtain ⟨d,Y,E,I,U,V,J,l,t,bd,yh,re,ri,te,si,vj,pj,band,read,pl,pu,tl,su,overlap⟩ :=
    thermal_chord_read w kc lp two three four geo other pt pos st
  exact ⟨d,Y,E,I,U,V,J,l,t,bd,yh,
    fun _ _ first last => thermal_partition_quotient w (ro_times w ps pr six) first last yh,
    re,ri,te,si,vj,pj,band,read,pl,pu,tl,su,overlap,thermal_chord_secant w pt pos pl tl su⟩

#print axioms thermal_tangent_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
