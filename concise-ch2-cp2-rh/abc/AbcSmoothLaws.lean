import AbcSmoothLast
import AbcSmoothBackward
import AbcSmoothBorder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Estimates with no multiplicity restriction, classification for at
    most two prime rows, and a separate equivalence for the open case. -/
def AbcSmoothLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∃ d t F E N R n, IntrinsicSum Q e e d ∧ IntrinsicSum Q d e t ∧
    am_mul Q e o d d F ∧ am_mul Q e o d F E ∧ am_mul Q e o t t N ∧ am_mul Q e o d t R ∧
    AbcPoint Q e o e E N n R ∧ CountLength Q e o R d ∧ Smaller Q e o R N ∧
    (∀ a b c u r j, AbcPoint Q e o a b c u r → CountLength Q e o r j →
      Within Q e o j d → Smaller Q e o r c → SameRow Q r R ∧ SameRow Q c N ∧
        ((SameRow Q a e ∧ SameRow Q b E) ∨ (SameRow Q b e ∧ SameRow Q a E))) ∧
    (∀ k h, rc_count Q e o h → (¬ SameRow Q h o) →
      (AbcSmoothFewBound Q e o d k h ↔ AbcEstimate Q e o N R k h)) ∧
    (∀ k, rc_count Q e o k → ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      rpow_at Q e o d k h ∧ AbcSmoothFewBound Q e o d k h) ∧
    (∀ s k l a b j, rc_count Q e o s → (¬ SameRow Q s o) →
      AbcSmoothEntry Q e o s k l a b j →
      ∃ c u r i, AbcPoint Q e o a b c u r ∧ CountLength Q e o r i ∧
        CountDvd Q e o r s ∧ Smaller Q e o s c ∧
          (Within Q e o i d → SameRow Q s R ∧ SameRow Q r R ∧ SameRow Q c N ∧
            ((SameRow Q a e ∧ SameRow Q b E) ∨ (SameRow Q b e ∧ SameRow Q a E)))) ∧
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s k l, rc_count Q e o s → Smaller Q e o T s →
        rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
        ∃ V z, rc_count Q e o V ∧ am_mul Q e o V V z ∧ Smaller Q e o z s ∧
          AbcAtMost Q e o V (fun a b j => AbcSmoothEntry Q e o s k l a b j ∧
            ∃ v, rpow_at Q e o j F v ∧ Within Q e o v s)) ∧
  (∀ k, rc_count Q e o k →
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ Y s, rc_count Q e o Y → Smaller Q e o T Y → rc_count Q e o s →
        (¬ SameRow Q s o) → Within Q e o s Y →
        ∃ W V, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧
          rpow_at Q e o W k V ∧ Smaller Q e o V Y ∧
          AbcSmoothCodes Q e o W (fun x => AbcSmooth Q e o s x ∧ Within Q e o x Y)) ∧
  (∀ d, rc_count Q e o d → (¬ SameRow Q d o) →
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s k l x y, rc_count Q e o s → Smaller Q e o T s →
        rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
        rc_count Q e o x → (¬ SameRow Q x o) → am_mul Q e o s x y →
        ∃ V z, rc_count Q e o V ∧ (¬ SameRow Q V o) ∧
          rpow_at Q e o V d z ∧ Smaller Q e o z y ∧
          AbcAtMost Q e o V (fun a b j => AbcSmoothEntry Q e o s k l a b j ∧
            ∃ v, rpow_at Q e o j d v ∧ Within Q e o v x)) ∧
  (∀ d g, rc_count Q e o d → (¬ SameRow Q d o) → IntrinsicSum Q d e g →
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s k l y, rc_count Q e o s → Smaller Q e o T s →
        rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
        rpow_at Q e o s g y →
        ∃ V z, rc_count Q e o V ∧ rpow_at Q e o V d z ∧ Smaller Q e o z y ∧
          AbcAtMost Q e o V (AbcSmoothEntry Q e o s k l)) ∧
  (∀ m d, rc_count Q e o m → IntrinsicSum Q m e d →
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s k l x, rc_count Q e o s → Smaller Q e o T s →
        rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
        rpow_at Q e o s m x →
        AbcAtMost Q e o s (fun a b j => AbcSmoothEntry Q e o s k l a b j ∧
          ∃ v, rpow_at Q e o j d v ∧ Within Q e o v x)) ∧
  (AbcUniform Q e o ↔ AbcSmoothLinear Q e o) ∧
  (AbcUniform Q e o ↔ AbcSmoothTarget Q e o)

theorem abc_smooth_laws (w : rw_marked Q e o f M D P) : AbcSmoothLaws Q e o := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus d e
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  obtain ⟨F,hF,four⟩ := cd_mul w hd hd
  obtain ⟨E,_,eight⟩ := cd_mul w hd hF
  obtain ⟨N,_,nine⟩ := cd_mul w ht ht
  obtain ⟨R,_,six⟩ := cd_mul w hd ht
  obtain ⟨n,pt,len,lt⟩ := abc_smooth_nine w two three four eight nine six
  refine ⟨⟨d,t,F,E,N,R,n,two,three,four,eight,nine,six,pt,len,lt,
    fun _ _ _ _ _ _ => abc_smooth_exception w two three four eight nine six,
    fun _ _ => abc_smooth_few_iff w two three four eight nine six,?_,
    fun _ _ _ _ _ _ => abc_smooth_last w two three four eight nine six,
    abc_smooth_small w two ((ri_double w two).mp four)⟩,
    fun _ => abc_smooth_width w,fun _ => abc_smooth_budget w,
    fun _ _ => abc_smooth_count w,fun _ _ => abc_smooth_border w,
    abc_smooth_linear_iff w,abc_smooth_iff w⟩
  intro k hk
  obtain ⟨h,dk,hh,nh,_⟩ := abc_power w hd nd hk
  exact ⟨h,hh,nh,dk,abc_smooth_uniform w two three four eight nine six dk⟩

#print axioms AbcSmoothLaws
#print axioms abc_smooth_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
