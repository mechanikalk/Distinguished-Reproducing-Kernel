import ThermalBlankPassage
import ThermalBlankCounts
import ThermalObservedCut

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

/-- At the old and new peaks, compare the two measured intervals
    with the blank rows of the very same collections. The count for
    the unit numerator is identified by the single blank. -/
def ContactCut (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (V' : X → Prop) : Prop :=
  let Y' := RetainedRows Q e o K L V'
  ∃ y z m j h k a S t s Z U N G W,
    RadiusPeak Q e o V' y m ∧ RadiusPeak Q e o Y' z j ∧ ro_less Q e o m j ∧
    K y y z ∧ (∃ b, MatchedRows Q e o K L V' b ∧ L b b z) ∧
    (∀ x, V' x → ¬ SameRow Q z x) ∧
    (∀ i W', RetentionAfter Q e o K L Y' i W' → W' o ∧ W' y ∧ W' z) ∧
    IntrinsicSum Q e m h ∧ IntrinsicSum Q e j k ∧ IntrinsicSum Q h h a ∧
    rc_count Q e o a ∧ am_mul Q e o a S e ∧ IntrinsicSum Q S S t ∧
    (∀ b, am_mul Q e o b S e ↔ SameRow Q b a) ∧
    (∀ A q, IntrinsicSum Q A A q → (SingleBlank Q e o L V' q ↔ SameRow Q A S)) ∧
    ModeReading Q e o K L a e Z U N ∧
    ObservedCut Q e o K L a e Z U G W o y z ∧ MixedReadings Q e o y z h k t s ∧
    (∃ w₁ w₂ m₁ m₂ p T i j q, CutAt Q e o K L a e Z U G W o y z w₁ w₂ m₁ m₂ p ∧
      IntrinsicSum Q m₁ m₂ T ∧ am_mul Q e o T i m₁ ∧ am_mul Q e o T j m₂ ∧
      ro_positive Q e o i ∧ ro_positive Q e o j ∧ IntrinsicSum Q i j e ∧
      CutMoment Q e o t s i j q ∧ SpreadMean Q e o t s q ∧
      (¬ ∃ x, BlankOn Q e o L V' q x) ∧ SplitBlank Q e o L Y' q ∧
      ∀ l W', RetentionAfter Q e o K L (SameRow Q o) l W' → ¬ SingleBlank Q e o L W' q) ∧
    (∀ q, SingleBlank Q e o L V' q ↔ SameRow Q q t) ∧
    (∀ q, SingleBlank Q e o L Y' q ↔ SameRow Q q s) ∧
    ∀ q, (SpreadMean Q e o t s q ↔ ro_less Q e o s q ∧ ro_less Q e o q t) ∧
      (SpreadMean Q e o t s q ↔ (¬ ∃ x, BlankOn Q e o L V' q x) ∧ SplitBlank Q e o L Y' q) ∧
      (SpreadMean Q e o t s q → (∃ H b, RadialCell Q e o H q b) ∧
        ∀ i W', RetentionAfter Q e o K L (SameRow Q o) i W' → ¬ SingleBlank Q e o L W' q) ∧
      ∀ u v, IntrinsicSum Q u v e → CutMoment Q e o t s u v q →
        ∀ a b, IntrinsicSum Q a b e → (CutMoment Q e o t s a b q ↔ SameRow Q a u ∧ SameRow Q b v)

/-- All ingredients are supplied by one positive evaluation from
    the blank. No intervening collection or arbitrary weight is used. -/
theorem thermal_contact_cut (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (ee : Q e e)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e b) {V' : X → Prop}
    (nz : ¬ SameRow Q n o) (run : RetentionAfter Q e o K L (SameRow Q o) n V') :
    ContactCut Q e o K L V' := by
  obtain ⟨y,m,h₀,a,S,t₀,top,_,pm,em,hh,ca,ra,_,ase,ss,first,test,unique⟩ :=
    thermal_blank_counts w k' l' ee two three nz run
  obtain ⟨z,j,_,_,yz,partner,_,_,_,_,mj,_,later,fresh,_⟩ := thermal_retained_peak w k' l' top
  obtain ⟨Z,U,N,G,W,read,_,intervals⟩ :=
    thermal_observed_family w k' l' ca (count_one w) (am_one_live w) two ra
  have cut := intervals o y z o m j (ap_zero w o) top.2.1 later.2.1 ((ro_pos_iff w).mp pm) mj
  have witness := cut
  obtain ⟨w₁,w₂,m₁,m₂,p,_,_,actual,_,_,_,_,_,_,_,_,_,_,
    h,k,t,s,T,_,_,i,l,_,_,mix,_,sum,_,ti,tl,_,_,pi,pl,_,_,il,_⟩ := witness
  have pass := thermal_blank_passage w k' l' ee two nz run top later mix
  have copy := mix
  obtain ⟨hy,kz,_,_,_,_,_,_,means⟩ := copy
  have eh := (shell_equations (m:=o) w top.2.1).1.mp hy
  have ek := (shell_equations (m:=o) w later.2.1).1.mp kz
  have eq := (an_group w).single em eh
  have st := (ag_rows w am_refl am_refl ((pass.1 t₀).mp first)).mp ss
  have start := thermal_retention_keep run o am_refl
  obtain ⟨_,q,_,mean,_⟩ := means i l pi pl il
  have avg : SpreadMean Q e o t s q := ⟨i,l,pi,pl,il,mean⟩
  have jump := (pass.2.2 q).2.1.mp avg
  have skip := ((pass.2.2 q).2.2.1 avg).2
  refine ⟨y,z,m,j,h,k,a,S,t,s,Z,U,N,G,W,top,later,mj,yz,partner,fresh,?_,
    eh,ek,(ag_rows w eq eq am_refl).mp hh,ca,ase,st,unique,test,read,cut,mix,
    ⟨w₁,w₂,m₁,m₂,p,T,i,l,q,actual,sum,ti,tl,pi,pl,il,mean,avg,jump.1,jump.2,skip⟩,pass⟩
  intro _ _ next
  have keep := thermal_retention_keep next
  exact ⟨keep o (.inl start),keep y (.inl top.1),keep z later.1⟩

#print axioms ContactCut
#print axioms thermal_contact_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
