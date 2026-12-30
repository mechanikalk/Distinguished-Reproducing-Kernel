import RHBandDescent
import RHIndexSum


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

theorem locality_zero (w : rw_marked Q e o f M D P) : WeightTrivial Q e o o :=
  fun _ root => weight_unsigned w (sixth_live w root).1 (rpow_zero (sixth_live w root).1)

/-- Once the total character is trivial, a part descends exactly when
    its complement descends. Cancellation alone does not give either. -/
theorem locality_complement (w : rw_marked Q e o f M D P)
    (sum : IntrinsicSum Q m n p) (tot : WeightTrivial Q e o p) :
    WeightTrivial Q e o m ↔ WeightTrivial Q e o n := by
  obtain ⟨a,ma⟩ := (an_group w).reversible.onto m o
  obtain ⟨b,nb⟩ := (an_group w).reversible.onto n o
  exact ⟨fun h => weight_tensor w (ro_back w (an_swap w sum) ma) tot (weight_flip w ma h),
    fun h => weight_tensor w (ro_back w sum nb) tot (weight_flip w nb h)⟩

/-- Product descent on every subpacket is exactly labelwise descent.
    Only finite subpackets are quantified over, even for an infinite ambient set. -/
theorem locality_all (w : rw_marked Q e o f M D P) :
    ∀ (ι : Type) (I : ι → Prop) (χ : ι → X),
    (∀ i, I i → WeightTrivial Q e o (χ i)) ↔
    ∀ J H, IndexSum Q o J H → (∀ i, J i → I i) →
      ∀ t, H (fun i x => x = χ i) t → WeightTrivial Q e o t := by
  intro ι I χ
  constructor
  · intro each J H sum
    refine sum (fun S F => (∀ i, S i → I i) →
      ∀ t, F (fun i x => x = χ i) t → WeightTrivial Q e o t) ?_ ?_
    · intro _ t h
      cases h
      exact locality_zero w
    rintro S F i ih _ sub t ⟨a,b,s,h,p⟩
    subst b
    exact weight_tensor w p (ih (fun j hj => sub j (.inl hj)) a s) (each i (sub i (.inr rfl)))
  intro all i hi
  have singleton := index_next (α:=i) (index_empty (Q:=Q) (o:=o)) (fun h => h)
  refine all _ _ singleton ?_ (χ i) ⟨o,χ i,rfl,rfl,?_⟩
  · rintro j (bad|rfl)
    · exact bad.elim
    exact hi
  exact ((an_group w).reversible.toProbeSum.zero (ra_origin w) (χ i)).1

/-- The opposite unit weights fail on their own and cancel on the same
    nonidentity sixth root. The weights, root and actions are constructed. -/
theorem locality_opposite (w : rw_marked Q e o f M D P) :
    ∃ n, Whole Q e o e ∧ Whole Q e o n ∧ IntrinsicSum Q e n o ∧
      WeightTrivial Q e o o ∧ ¬ WeightTrivial Q e o e ∧ ¬ WeightTrivial Q e o n ∧
      ∃ z p q, MuSix Q e o z ∧ WeightValue Q e o z e p ∧ WeightValue Q e o z n q ∧
        am_mul Q e o p q e ∧ ¬ SameRow Q p e ∧ ¬ SameRow Q q e := by
  obtain ⟨n,en⟩ := (an_group w).reversible.onto e o
  obtain ⟨u,v,pair⟩ := sixth_pair w
  have root : MuSix Q e o u := ⟨n,sixth_cube w pair en,sign_unit w en⟩
  have one : Whole Q e o e := .inl (count_one w)
  have neg := whole_neg w one en
  have nu := (sixth_not_unit w pair).1
  have live := (sixth_live w root).1
  have act := weight_unsigned w live (rpow_one w live)
  have bad : ¬ WeightTrivial Q e o e :=
    fun h => nu (weight_value_unique w root act (h u root))
  obtain ⟨q,hq⟩ := weight_value_total w root neg
  have prod := (weight_value_sum w root act hq en).mp (locality_zero w u root)
  refine ⟨n,one,neg,en,locality_zero w,bad,fun h => bad ((weight_negate w en).mpr h),
    u,u,q,root,act,hq,prod,nu,?_⟩
  intro eq
  exact nu (am_rev (am_congr w prod (am_one_right w live) am_refl eq))

#print axioms locality_zero
#print axioms locality_complement
#print axioms locality_all
#print axioms locality_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
