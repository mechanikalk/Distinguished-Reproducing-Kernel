import BInLayer

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Quantify over the original closed family, which may itself
    contain poles at every scale. -/
def BInReach (Q : X → X → Prop) (e o A B n k : X) : Prop :=
  (∀ z, BPoFamily Q e o A B n k z → BPoFamily Q e o A B n n z) ∧
  ∀ C x, BUClosed Q e o A B C → BULive Q e o A B x → BUFree Q e o A B C x →
    ∃ z, BPoFamily Q e o A B n k z ∧ BUSpan Q e o A B C x z ∧ BUFree Q e o A B C z

/-- Drop strictly below the first pole and apply the preceding result
    there too. A chord between the two poles cannot return to C,
    since that would undo the strict drop. -/
theorem bin_deepen (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k) (nk : am_mul Q e o n k l)
    (old : BInReach Q e o A B n k) : BInReach Q e o A B n l := by
  have hl := whole_mul w (.inl prime.1) hk nk
  refine ⟨fun z hit => old.1 z ⟨hit.1,bin_layer_sub w prime hk nk hit.2⟩,?_⟩
  intro C x closed live free
  obtain ⟨u,pu,xu,fu⟩ := old.2 C x closed live free
  rcases bin_layer_cases w prime hl pu.1 with good|ou
  · exact ⟨u,good,xu,fu⟩
  obtain ⟨y,uy,miss,no⟩ := fu.2 u bu_seed fu.1
  have py := (bu_span w closed pu.1).1 y uy
  obtain ⟨v,pv,yv,fv⟩ := old.2 C y closed py (bu_replace fu uy miss)
  have xv := bu_nested xu (bu_nested uy yv)
  rcases bin_layer_cases w prime hl pv.1 with good|ov
  · exact ⟨v,good,xv,fv⟩
  have ne : ¬ SameRow Q u v :=
    fun uv => no ((bu_span w closed py).2.1 v u yv (am_rev uv))
  obtain ⟨a,pt⟩ := pu.1
  obtain ⟨b,other⟩ := pv.1
  obtain ⟨z,_,_,_,chord⟩ := bcu_secant w hA hB pt other ne
  have line := (bcu_lines w chord).1
  have pz := (bin_cross w two prime hA hB hk ek nk pu pv ne line).mpr
    ⟨fun h => (ou h).elim,fun h => (ov h).elim⟩
  have xz := (bu_span w closed live).2.2 u v z xu xv line
  exact ⟨z,pz,xz,bu_replace free xz (fun cz => no (bu_nested yv (bpo_back w line cz).2))⟩

theorem bin_reach (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (pow : rpow_at Q e o n i d) :
    ∃ k, am_mul Q e o n d k ∧ Whole Q e o k ∧ BPEven Q e o n k ∧ BInReach Q e o A B n k := by
  refine rpow_induct pow (fun _ D => ∃ k, am_mul Q e o n D k ∧ Whole Q e o k ∧
    BPEven Q e o n k ∧ BInReach Q e o A B n k) ?_ ?_
  · intro _ D _ de
    have en := am_one_right w (cd_axis w prime.1)
    exact ⟨n,am_move w en am_refl (am_rev de) am_refl,.inl prime.1,
      ⟨e,.inl (count_one w),en⟩,fun _ hit => hit,
      fun _ _ => bpo_span w two prime hA hB mask nh⟩
  rintro _ _ D E _ ⟨k,nd,hk,ek,reach⟩ _ ne
  obtain ⟨l,nk,_⟩ := am_total w (cd_axis w prime.1) k
  exact ⟨l,am_move w nk am_refl (am_congr w nd ne am_refl am_refl) am_refl,
    whole_mul w (.inl prime.1) hk nk,⟨k,hk,nk⟩,bin_deepen w two prime hA hB hk ek nk reach⟩

#print axioms BInReach
#print axioms bin_deepen
#print axioms bin_reach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
