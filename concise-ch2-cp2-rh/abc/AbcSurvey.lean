import AbcCoverage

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

variable {F : X}

/-- Once the three input lengths are fixed, every sufficiently large
    base gives the same guarantee, including bases above any request. -/
def AbcSurvey (Q : X → X → Prop) (e o F l p q h u d k : X) : Prop :=
  AbcSpan Q e o l p q h u d k ∧ rc_count Q e o h ∧ rc_count Q e o u ∧
  rc_count Q e o d ∧ rc_count Q e o k ∧
  (∀ x, rc_count Q e o x → ∃ B, rc_count Q e o B ∧ Smaller Q e o F B ∧
    Smaller Q e o d B ∧ Smaller Q e o x B) ∧
  ∀ B, rc_count Q e o B → Smaller Q e o F B → Smaller Q e o d B →
    ∃ H R W, rpow_at Q e o B h H ∧ rpow_at Q e o B u R ∧ rpow_at Q e o B k W ∧
      AbcCoverage Q e o B l F H R W

theorem abc_survey (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e F) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q) :
    ∃ h u d k, AbcSurvey Q e o F l p q h u d k := by
  obtain ⟨h,u,d,k,span,hh,hu,hd,hk⟩ := abc_span w hl hp hq
  refine ⟨h,u,d,k,span,hh,hu,hd,hk,fun _ => abc_base_above w two hd,?_⟩
  intro B hB FB dB
  have ax := cd_axis w hB
  obtain ⟨H,_,bh,_⟩ := rpow_total w ax hh
  obtain ⟨R,_,br,_⟩ := rpow_total w ax hu
  obtain ⟨W,_,bw,_⟩ := rpow_total w ax hk
  exact ⟨H,R,W,bh,br,bw,abc_coverage w hl nl hp hq span two hB FB dB bh br bw⟩

/-- Size bound specialized to the strict condition r^(k+1) < c^k.
    Both the number of slots l and the scale parameter t can grow. -/
def AbcExponentCount (Q : X → X → Prop) (e o F : X) : Prop :=
  ∀ k l t, rc_count Q e o k → (¬ SameRow Q k o) → rc_count Q e o l →
    (¬ SameRow Q l o) → rc_count Q e o t → (¬ SameRow Q t o) →
    ∃ K z' z q i p h u d j, IntrinsicSum Q k e K ∧ IntrinsicSum Q t t z' ∧
      IntrinsicSum Q z' t z ∧ am_mul Q e o z K q ∧ am_mul Q e o t l i ∧
      am_mul Q e o i k p ∧ AbcSurvey Q e o F l p q h u d j ∧
      (∀ v, am_mul Q e o h k v → am_mul Q e o u K v) ∧
      ∀ B H W, rc_count Q e o B → Smaller Q e o F B → Smaller Q e o d B →
        rpow_at Q e o B h H → rpow_at Q e o B j W →
        AbcAtMost Q e o W (AbcFailure Q e o k H)

theorem abc_exponent_count (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e F) : AbcExponentCount Q e o F := by
  intro k l t hk _ hl nl ht _
  obtain ⟨K,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨z',z,q,i,p,tt,zt,zK,tl,ik,hp,hq,same⟩ := abc_cutoff w hk kl hl ht
  obtain ⟨h,u,d,j,survey⟩ := abc_survey w two hl nl hp hq
  have span := survey.1
  obtain ⟨ql,a,_,_,_,_,pp,ap,_⟩ := span
  have cross := fun v (hv : am_mul Q e o h k v) => same h a u v ql pp ap hv
  refine ⟨K,z',z,q,i,p,h,u,d,j,kl,tt,zt,zK,tl,ik,survey,cross,?_⟩
  intro B H W hB FB dB bh bw
  obtain ⟨R,_,br,_⟩ := rpow_total w (cd_axis w hB) survey.2.2.1
  have cap := abc_coverage w hl nl hp hq survey.1 two hB FB dB bh br bw
  exact abc_count_failure w hk kl hB bh br cross cap.2.2

#print axioms AbcSurvey
#print axioms abc_survey
#print axioms AbcExponentCount
#print axioms abc_exponent_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
