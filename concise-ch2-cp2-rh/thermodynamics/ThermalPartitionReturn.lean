import RHPolarSelection
import ThermalPartitionJoint
import ThermalUnweighted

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

/-- Compare arbitrary positive count ratios in the finite range.
    The actual least upper values and their quotient supply the
    partition secant and the raw first law on a single common band. -/
theorem thermal_partition_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s k g u G₁ G₂ c,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      IntrinsicSum Q r s k ∧ am_mul Q e o s r g ∧
      IntrinsicSum Q e u o ∧ am_mul Q e o s G₁ u ∧ am_mul Q e o r G₂ u ∧
      IntrinsicSum Q s e c ∧ rc_count Q e o e ∧ ¬ SameRow Q e o ∧
      rc_count Q e o s ∧ rc_count Q e o c ∧ ro_less Q e o r s ∧ ro_less Q e o r c ∧
      (∀ T S, am_mul Q e o s T e → am_mul Q e o c S e → ro_positive Q e o S → ro_less Q e o S T) ∧
      ∀ a₁ b₁ n₁, rc_count Q e o a₁ → rc_count Q e o b₁ → ¬ SameRow Q b₁ o →
        IntrinsicSum Q b₁ b₁ n₁ → ro_less Q e o n₁ a₁ →
      ∀ a₂ b₂ n₂, rc_count Q e o a₂ → rc_count Q e o b₂ → ¬ SameRow Q b₂ o →
        IntrinsicSum Q b₂ b₂ n₂ → ro_less Q e o n₂ a₂ →
      ∃ T Z₁ x W p q A G N S Z₂ y z i j B H R,
        am_mul Q e o a₁ T b₁ ∧ ro_positive Q e o T ∧
        ShellTotal Q e o K L a₁ b₁ G₁ G₂ Z₁ ∧ ro_positive Q e o Z₁ ∧
        (∀ l, ShellTotal Q e o K L a₁ b₁ G₁ G₂ l ↔ SameRow Q l Z₁) ∧
        ModeGeometry Q e o K L r s T x W p q A G N ∧
        am_mul Q e o a₂ S b₂ ∧ ro_positive Q e o S ∧
        ShellTotal Q e o K L a₂ b₂ G₁ G₂ Z₂ ∧ ro_positive Q e o Z₂ ∧
        (∀ l, ShellTotal Q e o K L a₂ b₂ G₁ G₂ l ↔ SameRow Q l Z₂) ∧
        ModeGeometry Q e o K L r s S y z i j B H R ∧
        (ro_less Q e o S T →
        ∃ h d F C Z Y E I U V J l t X₁ X₂ b L₁ L₂ j' u' a' c' v' k',
          IntrinsicSum Q S h T ∧ ro_positive Q e o h ∧ IntrinsicSum Q B d A ∧ ro_positive Q e o d ∧
          am_mul Q e o F R N ∧ am_mul Q e o S C T ∧ am_mul Q e o C C Z ∧ am_mul Q e o Z F Y ∧
          am_mul Q e o Y H G ∧ am_mul Q e o Y Z₂ Z₁ ∧
          IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧
          am_mul Q e o T E U ∧ am_mul Q e o S I V ∧ IntrinsicSum Q V J U ∧ ro_positive Q e o J ∧
          RadialBand Q e o Y l t ∧ IntrinsicSum Q d l X₁ ∧ IntrinsicSum Q d t X₂ ∧
          EntropyBand Q e o d Y X₁ X₂ ∧ am_mul Q e o T X₁ J ∧ am_mul Q e o S X₂ J ∧
          am_mul Q e o T S b ∧ am_mul Q e o b l L₁ ∧ am_mul Q e o b t L₂ ∧
          am_mul Q e o h V L₁ ∧ am_mul Q e o h U L₂ ∧
          ro_positive Q e o j' ∧ IntrinsicSum Q l j' t ∧ IntrinsicSum Q X₁ j' X₂ ∧
          am_mul Q e o b j' u' ∧ am_mul Q e o h J u' ∧
          am_mul Q e o x y a' ∧ am_mul Q e o W z c' ∧ IntrinsicSum Q a' c' v' ∧
          ro_positive Q e o v' ∧ am_mul Q e o h v' J ∧ am_mul Q e o h h k' ∧ am_mul Q e o k' v' u')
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
  have ce := count_one w
  have cs := rc_succ (rc_succ ce two) three
  obtain ⟨c,four⟩ := (an_group w).reversible.toProbeSum.total s e
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨g,six,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) r
  have pg := ro_times w ps pr six
  have low := roc_next w three
  refine ⟨r,s,k,g,u,G₁,G₂,c,two,three,five,six,eu,sg,rw,four,ce,(ro_unit w).2,cs,rc_succ cs four,
    low,ro_trans w low (roc_next w four),?_,?_⟩
  · intro T S st cS pos
    obtain ⟨v,sv,_⟩ := am_total w (ad_axis w st) S
    exact (ro_dilate w ps sv st).mpr ⟨S,pos,ad_right w (an_group w) four sv am_one_left cS⟩
  intro a₁ b₁ n₁ ca cb nb bn lt a₂ b₂ n₂ ca' cb' nb' bn' lt'
  obtain ⟨T,Z₁,x,W,p,q,A,G,N,atb,pt,hot,pz,only,first,pp,pq,gz⟩ :=
    thermal_partition_sample w kc lp two three five six eu sg rw ca cb nb bn lt
  obtain ⟨S,Z₂,y,z,i,j,B,H,R,asb,pos,cold,pz',other,second,_,_,gz'⟩ :=
    thermal_partition_sample w kc lp two three five six eu sg rw ca' cb' nb' bn' lt'
  exact ⟨T,Z₁,x,W,p,q,A,G,N,S,Z₂,y,z,i,j,B,H,R,atb,pt,hot,pz,only,first,
    asb,pos,cold,pz',other,second,
    thermal_partition_joint w kc lp two three pg first second pt pos pp pq gz gz'⟩

#print axioms thermal_partition_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
