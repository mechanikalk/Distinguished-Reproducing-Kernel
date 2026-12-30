import AbcQuietInterval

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

/-- Arbitrary positive k and t, then a threshold before any scale.
    At every larger N fewer than sqrt(N) distinct heights through
    2N can be selected, and an interval longer than sqrt(2N) in the
    upper half works simultaneously for every index through k. -/
def AbcQuietLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ k c, rc_count Q e o k → rc_count Q e o c →
    AbcEarlyHeight Q e o k c ∨ ¬ AbcEarlyHeight Q e o k c) ∧
  ∀ k t, rc_count Q e o k → (¬ SameRow Q k o) → rc_count Q e o t → (¬ SameRow Q t o) →
    ∃ E m g l n h i a b K Z, AbcQuietIndices Q e o k t E m g l n h i a b K ∧
      rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ N, rc_count Q e o N → Smaller Q e o Z N →
        ∃ Y U V I, IntrinsicSum Q N N Y ∧ AbcQuietScale Q e o k a b h N Y U V I ∧
          AbcAtMost Q e o U (fun c d f' => SameRow Q c d ∧ SameRow Q c f' ∧ Within Q e o c Y ∧
            ∃ j, rc_count Q e o j ∧ Within Q e o j k ∧ AbcEarlyHeight Q e o j c) ∧
          AbcQuietInterval Q e o k N Y I

theorem abc_quiet_laws (w : rw_marked Q e o f M D P) : AbcQuietLaws Q e o := by
  refine ⟨fun _ _ => abc_quiet_decide w,?_⟩
  intro k t hk _ ht nt
  obtain ⟨E,m,g,l,n,h,i,a,b,K,idx,hm,hg,hn,ha,hb,gh,an'⟩ := abc_quiet_indices w hk ht
  obtain ⟨Z,hZ,nZ,room⟩ := abc_quiet_scale w hk ht nt idx hm hg hn ha hb gh an'
  refine ⟨E,m,g,l,n,h,i,a,b,K,Z,idx,hZ,nZ,?_⟩
  intro N hN ZN
  obtain ⟨Y,NN⟩ := (an_group w).reversible.toProbeSum.total N N
  obtain ⟨U,V,I,data⟩ := room N Y hN ZN NN
  exact ⟨Y,U,V,I,NN,data,abc_quiet_count w hk data,abc_quiet_interval w hk hN NN data⟩

#print axioms AbcQuietLaws
#print axioms abc_quiet_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
