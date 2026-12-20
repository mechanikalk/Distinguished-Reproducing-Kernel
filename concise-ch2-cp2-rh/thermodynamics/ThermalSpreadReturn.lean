import ThermalSpreadChange
import ThermalSpreadCensus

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

/-- The first spreads are fixed by a census and reproduce the
    unit on the reciprocal radii. The same weights on the raw
    energies give a conserved linear combination with the product
    of the two second forms. Comparing any two positive stages
    fixes both the relative scale and the constant. -/
theorem thermal_spread_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s c k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
        am_mul Q e o r r c ∧ IntrinsicSum Q r s k ∧
        rc_count Q e o e ∧ (¬ SameRow Q e o) ∧ rc_count Q e o r ∧
        (¬ SameRow Q r o) ∧ ro_less Q e o e r ∧
        (∀ i, rc_count Q e o i → ¬ SameRow Q i o →
          ∃ m p T S D C V G, SpreadReport Q e o K L r s k i m p T S D C V G) ∧
        (∀ i m p T S D C V G, SpreadReport Q e o K L r s k i m p T S D C V G →
          am_mul Q e o m p e ∧
          ∃ u v E h, IntrinsicSum Q T T v ∧ IntrinsicSum Q S S u ∧
            ro_positive Q e o u ∧ ro_positive Q e o v ∧ IntrinsicSum Q u v e ∧
            am_mul Q e o u m v ∧ am_mul Q e o v p u ∧
            SpreadMix Q e o u v m p e ∧ IntrinsicSum Q D C V ∧ SpreadMix Q e o u v D C E ∧
            am_mul Q e o r E h ∧ IntrinsicSum Q h G c ∧
            (∃ h R t, ProjectionCensus Q e o m h R ∧ IntrinsicSum Q e m h ∧
              am_mul Q e o h h R ∧ am_mul Q e o m h t ∧ IntrinsicSum Q h t R ∧
              am_mul Q e o u R h ∧ am_mul Q e o v R t ∧
              ∀ a b, IntrinsicSum Q a b e →
                ((∃ H W, ProjectionCensus Q e o m H W ∧ am_mul Q e o a W H) ↔
                 SameRow Q a u ∧ SameRow Q b v)) ∧
            ∀ a b, IntrinsicSum Q a b e →
              (SpreadMix Q e o a b m p e ↔
                (SameRow Q m p ∧ Aligned Q e a) ∨ (SameRow Q a u ∧ SameRow Q b v)) ∧
              (SpreadMix Q e o a b m p e → ∀ Y, SpreadMix Q e o a b D C Y ↔ SameRow Q Y E)) ∧
        ∀ i m p T S D C V G j n q T' S' D' C' V' G',
          SpreadReport Q e o K L r s k i m p T S D C V G →
          SpreadReport Q e o K L r s k j n q T' S' D' C' V' G' →
          ro_less Q e o i j →
          ro_less Q e o G G' ∧ ro_less Q e o V V' ∧
          ∃ u v u' v' E I h l, IntrinsicSum Q u v e ∧ SpreadMix Q e o u v m p e ∧
            SpreadMix Q e o u v D C E ∧ IntrinsicSum Q u' v' e ∧ SpreadMix Q e o u' v' n q e ∧
            SpreadMix Q e o u' v' D' C' I ∧
            (∀ a b, IntrinsicSum Q a b e → SpreadMix Q e o a b m p e →
              ∀ Y, SpreadMix Q e o a b D C Y ↔ SameRow Q Y E) ∧
            (∀ a b, IntrinsicSum Q a b e → SpreadMix Q e o a b n q e →
              ∀ Y, SpreadMix Q e o a b D' C' Y ↔ SameRow Q Y I) ∧
            am_mul Q e o r E h ∧ IntrinsicSum Q h G c ∧ am_mul Q e o r I l ∧
            IntrinsicSum Q l G' c ∧ ro_less Q e o I E ∧
            (∃ a b, ro_positive Q e o a ∧ IntrinsicSum Q I a E ∧
              IntrinsicSum Q a a b ∧ IntrinsicSum Q G b G') ∧
            ∀ t z, (∃ x y, am_mul Q e o t E x ∧ IntrinsicSum Q x G z ∧
              am_mul Q e o t I y ∧ IntrinsicSum Q y G' z) ↔ SameRow Q t r ∧ SameRow Q z c
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨s,three⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  have ce := count_one w
  have cr := rc_succ ce two
  obtain ⟨c,four,_⟩ := am_total w (am_star_axis w (rc_self w cr)) r
  obtain ⟨_,nine,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ cr three))) s
  refine ⟨r,s,c,k,two,three,four,five,ce,am_one_live w,cr,roc_live w ce two,roc_next w two,
    fun _ => thermal_spread_report w ee kc lp two three five,?_,?_⟩
  · intro i m p T S D C V G reading
    obtain ⟨u,v,E,h,tt,ss,pu,pv,uv,um,vp,hit,sum,mix,re,hg,all⟩ :=
      thermal_spread_read w ee kc lp two three five four reading
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,obs,_⟩ := reading
    obtain ⟨cm,_,_,_,_,mp,_⟩ := thermal_observation_read w ee kc lp two three five obs
    exact ⟨mp,u,v,E,h,tt,ss,pu,pv,uv,um,vp,hit,sum,mix,re,hg,
      thermal_spread_census w cm uv um,all⟩
  intro i m p T S D C V G j n q T' S' D' C' V' G' one next
  exact thermal_spread_change w ee kc lp two three five four nine one next

#print axioms thermal_spread_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
