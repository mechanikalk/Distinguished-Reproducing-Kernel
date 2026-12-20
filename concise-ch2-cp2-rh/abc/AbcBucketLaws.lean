import AbcBucketSparse
import AbcRadicalSplit
import AbcVaryingCut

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

/-- Bound every label attached to a sum on the weak side of the
    radical comparison, including equality. -/
def AbcLargeSparse (Q : X → X → Prop) (e o m d k : X) : Prop :=
  ∀ L, rc_count Q e o L →
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
        ∃ W G, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ am_mul Q e o L W G ∧
          Smaller Q e o G Y ∧ AbcAtMost Q e o W (AbcLargeRadical Q e o m d k Y)

/-- The open estimate is confined to the strict side, for each fixed
    exponent. Its bound must be shared by all sums and all labels. -/
def AbcSmallLimit (Q : X → X → Prop) (e o u : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∀ m v d, AbcBucketIndices Q e o k u m v d →
      ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
        ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
          ∃ W, rc_count Q e o W ∧ Smaller Q e o W Y ∧
            AbcAtMost Q e o W (AbcSmallRadical Q e o m d k Y)

theorem abc_large_sparse (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hu : rc_count Q e o u) (hd : rc_count Q e o d)
    (hm : rc_count Q e o m) (hv : rc_count Q e o v)
    (indices : AbcBucketIndices Q e o k u m v d) (light : AbcBucketSparse Q e o k m v) :
    AbcLargeSparse Q e o m d k := by
  intro L hL
  obtain ⟨Z,hZ,nZ,all⟩ := light L hL
  refine ⟨Z,hZ,nZ,?_⟩
  intro Y hY ZY
  obtain ⟨W,G,hW,nW,lw,gy,bound⟩ := all Y hY ZY
  exact ⟨W,G,hW,nW,lw,gy,abc_fewer bound
    (fun _ _ _ hit => abc_ceiling_light w hY (abc_large_light w hk hu hd hm hv indices hY hit))⟩

theorem abc_small_varying (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (small : AbcSmallLimit Q e o u) :
    AbcVaryingCut Q e o := by
  intro k hk nk
  obtain ⟨m,v,d,indices,hm,_,hv,_,hd,_,vm⟩ := abc_bucket_indices w hk nk hu nu
  obtain ⟨Z,hZ,nZ,all⟩ := small k hk nk m v d indices
  refine ⟨m,v,hm,hv,vm,Z,hZ,nZ,?_⟩
  intro Y hY ZY
  obtain ⟨W,hW,WY,bound⟩ := all Y hY ZY
  exact ⟨W,hW,WY,abc_fewer bound (fun _ _ _ => abc_high_small w hk hu hd indices hY)⟩

theorem abc_mass_small (u : X) (all : AbcMassLimit Q e o) : AbcSmallLimit Q e o u := by
  intro k hk nk m v d _
  obtain ⟨Z,hZ,nZ,lim⟩ := all k hk nk
  refine ⟨Z,hZ,nZ,?_⟩
  intro Y hY ZY
  obtain ⟨W,hW,WY,bound⟩ := lim Y hY ZY
  exact ⟨W,hW,WY,abc_fewer bound (fun _ _ _ hit => hit.1)⟩

/-- For every positive u the width construction and the estimate for
    c^d ≤ r^m are unconditional. The other side appears in an equivalence. -/
def AbcBucketLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (AbcUniform Q e o ↔ AbcVaryingCut Q e o) ∧
  ∀ u, rc_count Q e o u → (¬ SameRow Q u o) →
    (AbcUniform Q e o ↔ AbcSmallLimit Q e o u) ∧
    ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
      ∃ m v d, AbcBucketIndices Q e o k u m v d ∧ rc_count Q e o m ∧ (¬ SameRow Q m o) ∧
        rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ rc_count Q e o d ∧ (¬ SameRow Q d o) ∧
        Smaller Q e o v m ∧ AbcBucketSparse Q e o k m v ∧ AbcLargeSparse Q e o m d k ∧
        ∀ Y a b j, rc_count Q e o Y → AbcMass Q e o k Y a b j →
          (AbcLargeRadical Q e o m d k Y a b j ∨ AbcSmallRadical Q e o m d k Y a b j) ∧
          (AbcLargeRadical Q e o m d k Y a b j → ¬ AbcSmallRadical Q e o m d k Y a b j) ∧
          (AbcHigh Q e o m v k Y a b j → AbcSmallRadical Q e o m d k Y a b j)

theorem abc_bucket_laws (w : rw_marked Q e o f M D P) : AbcBucketLaws Q e o := by
  have mass := (abc_mass_laws w).2.2.1.mp
  have back := fun varying => abc_tail_uniform w (abc_varying_tail w varying)
  refine ⟨⟨fun all => abc_small_varying w (count_one w) (am_one_live w)
    (abc_mass_small e (mass all)),back⟩,?_⟩
  intro u hu nu
  refine ⟨⟨fun all => abc_mass_small u (mass all),
    fun small => back (abc_small_varying w hu nu small)⟩,?_⟩
  intro k hk nk
  obtain ⟨m,v,d,indices,hm,nm,hv,nv,hd,nd,vm⟩ := abc_bucket_indices w hk nk hu nu
  have light := abc_bucket_sparse w hk nk hu hm nm hv indices
  refine ⟨m,v,d,indices,hm,nm,hv,nv,hd,nd,vm,light,
    abc_large_sparse w hk hu hd hm hv indices light,?_⟩
  intro Y a b j hY hit
  exact ⟨abc_radical_split w hm hd hit,abc_radical_separate w,
    abc_high_small w hk hu hd indices hY⟩

#print axioms AbcLargeSparse
#print axioms AbcSmallLimit
#print axioms abc_large_sparse
#print axioms abc_small_varying
#print axioms abc_mass_small
#print axioms AbcBucketLaws
#print axioms abc_bucket_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
