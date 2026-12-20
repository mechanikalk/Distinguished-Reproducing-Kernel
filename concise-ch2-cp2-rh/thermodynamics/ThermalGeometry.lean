import RHPolarSelection
import ThermalHalfExample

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

/-- The two recovered proportions have actual shell representatives.
    Their squared radii give the normalized comparison and recover the
    finite change of the scaled sum. The origin is its zero endpoint. -/
theorem thermal_mode_geometry (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      ModeGeometry Q e o K L r s o e e o o o o e ∧
      (∀ a b d, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
        IntrinsicSum Q b b d → ro_less Q e o d a →
        ∃ T Y B Z x W p q A G E N U H F z j i, am_mul Q e o a T b ∧ ro_positive Q e o T ∧
          ModeReading Q e o K L a b Y B Z ∧ ro_positive Q e o Z ∧
          ModeGeometry Q e o K L r s T x W p q A G N ∧
          am_mul Q e o s Y p ∧ am_mul Q e o r B q ∧
          IntrinsicSum Q x W E ∧ am_mul Q e o T E U ∧
          IntrinsicSum Q r A E ∧ IntrinsicSum Q e H N ∧ IntrinsicSum Q A G H ∧
          ro_positive Q e o p ∧ ro_positive Q e o q ∧ ro_positive Q e o A ∧
          ro_positive Q e o G ∧ ro_positive Q e o H ∧
          am_mul Q e o r A F ∧ IntrinsicSum Q F H z ∧ am_mul Q e o k p z ∧
          am_mul Q e o r W j ∧ IntrinsicSum Q N j i ∧ am_mul Q e o s x i ∧
          (∃ y, hs_pair Q e o true e y e y N) ∧ ShiftFit Q e o e A G N ∧
          (∀ m g I c, ro_positive Q e o m → am_mul Q e o m k g →
            IntrinsicSum Q e g I → am_mul Q e o I d c →
            ∃ h i j, am_mul Q e o m z h ∧ am_mul Q e o m A i ∧ am_mul Q e o m H j ∧
              ro_positive Q e o i ∧ ro_less Q e o i j ∧ ro_less Q e o j h ∧
              (ro_less Q e o h e ↔ ro_less Q e o c a) ∧
              (SameRow Q h e ↔ SameRow Q c a) ∧ (ro_less Q e o e h ↔ ro_less Q e o a c)) ∧
          ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
            ∃ a' v y b' z' R, IntrinsicSum Q a c a' ∧ am_mul Q e o a v c ∧
              ModeReading Q e o K L a' b y b' z' ∧ ro_positive Q e o z' ∧
              am_mul Q e o R z' Z ∧ (∀ l, am_mul Q e o l z' Z ↔ SameRow Q l R) ∧
              ShiftFit Q e o v E N R ∧
              (ShiftFit Q e o v x i R ↔ IntrinsicSum Q v v e) ∧
              (IntrinsicSum Q v v e ↔ IntrinsicSum Q c c a)) ∧
      (∀ T x W p q A G N S y z i j B H R,
        ModeGeometry Q e o K L r s T x W p q A G N →
        ModeGeometry Q e o K L r s S y z i j B H R →
        ro_positive Q e o T → ro_real_square Q e o S →
        ro_positive Q e o p → ro_positive Q e o q →
        ∃ c d F l m C u J U V, am_mul Q e o c T S ∧ IntrinsicSum Q c d e ∧
          am_mul Q e o F R N ∧ ShiftFit Q e o d A G F ∧
          (∀ h, am_mul Q e o h R N ↔ SameRow Q h F) ∧
          am_mul Q e o p y l ∧ am_mul Q e o q z m ∧
          IntrinsicSum Q l m C ∧ am_mul Q e o d C u ∧ IntrinsicSum Q B u A ∧
          IntrinsicSum Q C B J ∧ ro_positive Q e o J ∧
          (∃ h k t, am_mul Q e o x y h ∧ am_mul Q e o W z k ∧
            IntrinsicSum Q h k t ∧ IntrinsicSum Q r J t) ∧
          am_mul Q e o T A U ∧ am_mul Q e o S B V ∧
          (∃ h g, IntrinsicSum Q S h T ∧ am_mul Q e o h J g ∧ IntrinsicSum Q V g U) ∧
          (ro_less Q e o S T → ro_positive Q e o d ∧ ro_less Q e o B A ∧ ro_less Q e o R N) ∧
          (¬ SameRow Q S o → ¬ SameRow Q S T →
            ∀ a b, ShiftFit Q e o e a b N ∧ ShiftFit Q e o d a b F ↔
              SameRow Q a A ∧ SameRow Q b G)) ∧
      (∀ m b, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o b → ¬ SameRow Q b o →
        ∃ d g I c, IntrinsicSum Q b b d ∧ am_mul Q e o m k g ∧ IntrinsicSum Q e g I ∧
          am_mul Q e o I d c ∧ rc_count Q e o c ∧ ro_less Q e o d c ∧
          (∃ a, rc_count Q e o a ∧ ro_less Q e o c a) ∧
          (∃ T x W p q A G N H F z, am_mul Q e o c T b ∧
            ModeGeometry Q e o K L r s T x W p q A G N ∧ IntrinsicSum Q e H N ∧
            am_mul Q e o r A F ∧ IntrinsicSum Q F H z ∧ am_mul Q e o m z e) ∧
          ∀ a, rc_count Q e o a → ro_less Q e o c a →
            ∃ T x W p q A G N H i j, am_mul Q e o a T b ∧
              ModeGeometry Q e o K L r s T x W p q A G N ∧ IntrinsicSum Q e H N ∧
              am_mul Q e o m A i ∧ am_mul Q e o m H j ∧ ro_positive Q e o i ∧
              ro_less Q e o i j ∧ ro_less Q e o j e) ∧
      ∃ a a' T S Y B Z Y' B' Z' x W p q A G E N i v R y z u l J F H,
        IntrinsicSum Q r r a ∧ IntrinsicSum Q a r a' ∧
        am_mul Q e o a T e ∧ am_mul Q e o a' S e ∧ ro_positive Q e o S ∧ ro_less Q e o S T ∧
        ModeReading Q e o K L a e Y B Z ∧ ModeReading Q e o K L a' e Y' B' Z' ∧
        ModeGeometry Q e o K L r s T x W p q A G N ∧ ModeGeometry Q e o K L r s S y z u l J F H ∧
        IntrinsicSum Q x W E ∧ am_mul Q e o s x i ∧ am_mul Q e o a v r ∧
        IntrinsicSum Q v v e ∧ am_mul Q e o r T v ∧
        am_mul Q e o R Z' Z ∧ ShiftFit Q e o v E N R ∧ ShiftFit Q e o v x i R ∧
        ro_less Q e o J A ∧ ro_less Q e o H N
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨s,three⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  have cr := rc_succ (count_one w) two
  have ck := count_add w cr (rc_succ cr three) five
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pk := ro_rise w pr.1 (ro_rise w pr.1 (ro_unit w) three) five
  exact ⟨r,s,k,two,three,five,thermal_origin_pair w k' l' two three,
    fun _ _ _ ca cb nb bd low => thermal_mode_record w k' l' two three five ca cb nb bd low,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fst snd pt ps pp pq =>
      thermal_variation w k' l' two three fst snd pt ps pp pq,
    fun _ _ cm nm cb nb => thermal_cold_pair w k' l' two three five ck pk cm nm cb nb,
    thermal_half_example w k' l' two three five⟩

#print axioms thermal_mode_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
