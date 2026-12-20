import ThermalMeasuredExchange
import ThermalUnweighted
import RHPolarSelection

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

/-- The measured energy balance from the unit row, with no
    independently supplied temperatures, energy changes, entropy
    readings, observed trajectory or assumption of conservation. -/
theorem thermal_exchange_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s k u G₁ G₂, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      IntrinsicSum Q e u o ∧ am_mul Q e o s G₁ u ∧ am_mul Q e o r G₂ u ∧
      (∀ n, rc_count Q e o n → ∃ B₀, OutputAfter Q e o K L n B₀) ∧
      (∀ i E' x z m p T S A N U V l h, RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h →
       ∀ j H' y v n q T' S' A' N' U' V' l' h', RetainedObservation Q e o K L r s k j H' y v n q T' S' A' N' U' V' l' h' →
       ro_less Q e o i j →
       ∃ a b Z₁ Z₂ A₁ A₂ D C F G k' J R Y Z H I P B' l₁ t₁ l₂ t₂ δ,
         rc_count Q e o a ∧ rc_count Q e o b ∧
         am_mul Q e o a T m ∧ am_mul Q e o a S e ∧ am_mul Q e o b T' n ∧ am_mul Q e o b S' e ∧
         ShellTotal Q e o K L a m G₁ G₂ Z₁ ∧ ShellTotal Q e o K L a e G₁ G₂ Z₂ ∧
         ShellTotal Q e o K L b n G₁ G₂ A₁ ∧ ShellTotal Q e o K L b e G₁ G₂ A₂ ∧
         IntrinsicSum Q D C V ∧ IntrinsicSum Q F G V' ∧
         ro_positive Q e o k' ∧ IntrinsicSum Q T k' T' ∧ IntrinsicSum Q S' k' S ∧
         IntrinsicSum Q D J F ∧ IntrinsicSum Q G R C ∧ ro_positive Q e o J ∧ ro_positive Q e o R ∧
         am_mul Q e o Y Z₁ A₁ ∧ am_mul Q e o Z A₂ Z₂ ∧
         EntropyBand Q e o P Y l₁ t₁ ∧ am_mul Q e o T' l₁ J ∧ am_mul Q e o T t₁ J ∧
         EntropyBand Q e o B' Z l₂ t₂ ∧ am_mul Q e o S l₂ R ∧ am_mul Q e o S' t₂ R ∧
         am_mul Q e o k' H J ∧ am_mul Q e o k' I R ∧ ro_positive Q e o I ∧ ro_less Q e o I H ∧
         ro_positive Q e o δ ∧ IntrinsicSum Q V δ V' ∧ IntrinsicSum Q R δ J) ∧
      ∀ b₀ B₀, OutputAfter Q e o K L b₀ B₀ →
        ∃ i j E' H' x z m p T S A N U V l h y v n q T' S' A' N' U' V' l' h',
        IntrinsicSum Q b₀ e i ∧ IntrinsicSum Q i e j ∧
        (∀ z, E' z ↔ B₀ z ∨ SameRow Q o z) ∧ (∀ z, H' z ↔ CellOutputs Q e o K L B₀ z) ∧
        RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h ∧
        RetainedObservation Q e o K L r s k j H' y v n q T' S' A' N' U' V' l' h' ∧
        ro_less Q e o h l' ∧ ∃ a b Z₁ Z₂ A₁ A₂ D C F G k' J R Y Z H I P B' l₁ t₁ l₂ t₂ δ,
          rc_count Q e o a ∧ rc_count Q e o b ∧
          am_mul Q e o a T m ∧ am_mul Q e o a S e ∧ am_mul Q e o b T' n ∧ am_mul Q e o b S' e ∧
          ShellTotal Q e o K L a m G₁ G₂ Z₁ ∧ ShellTotal Q e o K L a e G₁ G₂ Z₂ ∧
          ShellTotal Q e o K L b n G₁ G₂ A₁ ∧ ShellTotal Q e o K L b e G₁ G₂ A₂ ∧
          IntrinsicSum Q D C V ∧ IntrinsicSum Q F G V' ∧
          ro_positive Q e o k' ∧ IntrinsicSum Q T k' T' ∧ IntrinsicSum Q S' k' S ∧
          IntrinsicSum Q D J F ∧ IntrinsicSum Q G R C ∧ ro_positive Q e o J ∧ ro_positive Q e o R ∧
          am_mul Q e o Y Z₁ A₁ ∧ am_mul Q e o Z A₂ Z₂ ∧
          EntropyBand Q e o P Y l₁ t₁ ∧ am_mul Q e o T' l₁ J ∧ am_mul Q e o T t₁ J ∧
          EntropyBand Q e o B' Z l₂ t₂ ∧ am_mul Q e o S l₂ R ∧ am_mul Q e o S' t₂ R ∧
          am_mul Q e o k' H J ∧ am_mul Q e o k' I R ∧ ro_positive Q e o I ∧ ro_less Q e o I H ∧
          ro_positive Q e o δ ∧ IntrinsicSum Q V δ V' ∧ IntrinsicSum Q R δ J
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
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨_,six,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) r
  obtain ⟨_,four,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) r
  obtain ⟨_,nine,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) s
  refine ⟨r,s,k,u,G₁,G₂,two,three,five,eu,sg,rw,fun _ => thermal_output_after _ _,?_,?_⟩
  · intro i E' x z m p T S A N U V l h one j H' y v n q T' S' A' N' U' V' l' h' other
    exact thermal_measured_exchange w ee kc lp two three five six eu sg rw four nine one other
  intro b₀ B₀ run
  obtain ⟨i,j,E',H',x,z,m,p,T,S,A,N,U,V,l,h,y,v,n,q,T',S',A',N',U',V',l',h',_,_,_,_,
    ni,ij,old,last,one,other,_,_,_,_,_,_,_,_,_,_,gap,_⟩ :=
    thermal_output_observed w ee kc lp two three five four nine run
  exact ⟨i,j,E',H',x,z,m,p,T,S,A,N,U,V,l,h,y,v,n,q,T',S',A',N',U',V',l',h',ni,ij,old,last,
    one,other,gap,thermal_measured_exchange w ee kc lp two three five six eu sg rw four nine
      one other (roc_next w ij)⟩

#print axioms thermal_exchange_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
