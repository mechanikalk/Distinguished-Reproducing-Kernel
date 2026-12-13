import PrimeJacobianClassification
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# A component forced by agreement on a prime-order graph

For a rational label H of degree h, take D to be the coincidence
curve H(P) = H(Q). The input g parametrizes a graph in D. The
geometric hypotheses below isolate the degree budget for its components
and the coincidence bound on the normalization of each component.
-/

namespace CompactDualSpectrum.GridComparison.P256

variable {A X ι : Type*} [AddCommGroup A] [AddCommGroup X] [Fintype ι]

structure CoincidenceData (g : A →+ X) (ι : Type*) [Fintype ι] (h : ℕ) where
  D : Set X
  C : ι → Set X
  m : ι → ℕ
  pos : ∀ i, 0 < m i
  budget : ∑ i, m i ≤ h
  inside : ∀ i, C i ⊆ D
  cover : ∀ t, ∃ i, g t ∈ C i
  /-- Two maps to the projective line, each of degree h*m i, agree
  identically if they agree at more than the sum of their degrees.
  Thus the indicated translate is itself an entire component. -/
  translate : ∀ i (a : X) (S : Finset A), (∀ t ∈ S, g t ∈ C i) →
    (∀ t ∈ S, g t + a ∈ D) → 2*h*m i < S.card →
    ∃ j, ∀ z, z ∈ C i ↔ z + a ∈ C j

namespace CoincidenceData

variable {g : A →+ X} {h : ℕ} (L : CoincidenceData g ι h)

include L in
theorem components_le : Fintype.card ι ≤ h := by
  calc
    Fintype.card ι = ∑ _i : ι, 1 := by simp
    _ ≤ ∑ i, L.m i := Finset.sum_le_sum (fun i _ => L.pos i)
    _ ≤ _ := L.budget

theorem component_degree_le (i : ι) : L.m i ≤ h :=
  (Finset.single_le_sum (f := L.m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans L.budget

variable [Fintype A]

theorem many_on_component (hs : 2*h^2 < Fintype.card A) :
    ∃ (i : ι) (S : Finset A), (∀ t ∈ S, g t ∈ L.C i) ∧ 2*h*L.m i < S.card := by
  classical
  choose f hf using L.cover
  by_contra! bad
  have he := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := f) (fun t _ => Finset.mem_univ (f t))
  apply hs.not_ge
  calc
    Fintype.card A = ∑ i, (Finset.univ.filter (fun t => f t = i)).card := he
    _ ≤ ∑ i, 2*h*L.m i := Finset.sum_le_sum (fun i _ =>
      bad i _ (fun t ht => by rw [← (Finset.mem_filter.mp ht).2]; exact hf t))
    _ = 2*h*(∑ i, L.m i) := (Finset.mul_sum ..).symm
    _ ≤ 2*h*h := Nat.mul_le_mul_left _ L.budget
    _ = _ := by ring

private def graphStabilizer (g : A →+ X) (C : Set X) : AddSubgroup A where
  carrier := {t | ∀ z, z ∈ C ↔ z + g t ∈ C}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z
    rw [map_add, ← add_assoc]
    exact (hx z).trans (hy _)
  neg_mem' := by
    intro x hx z
    rw [map_neg]
    simpa only [add_neg_cancel_right, neg_add_cancel_right] using (hx (z + -g x)).symm

/-- If the degree budget is small, a component contains the entire
graph and its sum with itself stays inside the coincidence locus. -/
theorem forced_component (hp : (Fintype.card A).Prime)
    (hs : 2*h^2 < Fintype.card A) :
    ∃ i, (∀ t, g t ∈ L.C i) ∧ ∀ z ∈ L.C i, ∀ w ∈ L.C i, z+w ∈ L.D := by
  classical
  letI : Fact (Nat.card A).Prime := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  obtain ⟨i,S,hS,hsize⟩ := L.many_on_component hs
  have hin (t : A) : g t ∈ L.D := by
    obtain ⟨j,hj⟩ := L.cover t
    exact L.inside j hj
  have htrans (a : A) : ∃ j, ∀ z, z ∈ L.C i ↔ z + g a ∈ L.C j :=
    L.translate i (g a) S hS (fun t _ => by rw [← map_add]; exact hin _) hsize
  choose f hf using htrans
  have hc : Fintype.card ι < Fintype.card A :=
    L.components_le.trans_lt (lt_of_le_of_lt (by nlinarith) hs)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have hm : a-b ∈ graphStabilizer g (L.C i) := by
    change ∀ z, z ∈ L.C i ↔ z + g (a-b) ∈ L.C i
    intro z
    rw [hf a z, hf b (z + g (a-b)), he, map_sub, add_assoc, sub_add_cancel]
  have ht : graphStabilizer g (L.C i) = ⊤ := by
    apply (graphStabilizer g (L.C i)).eq_bot_or_eq_top_of_prime_card.resolve_left
    intro hb
    rw [hb, AddSubgroup.mem_bot] at hm
    exact hab (sub_eq_zero.mp hm)
  have stable (t : A) (z : X) : z ∈ L.C i ↔ z + g t ∈ L.C i := by
    have hmem : t ∈ graphStabilizer g (L.C i) := by rw [ht]; trivial
    exact hmem z
  obtain ⟨s,hs'⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have full (t : A) : g t ∈ L.C i := by
    have hu := (stable (t-s) (g s)).mp (hS _ hs')
    rwa [← map_add, add_sub_cancel] at hu
  refine ⟨i,full,?_⟩
  intro z hz w hw
  have hzw (t : A) (_ht : t ∈ S) : g t + w ∈ L.D := by
    rw [add_comm]
    exact L.inside i ((stable t w).mp hw)
  obtain ⟨j,hj⟩ := L.translate i w S hS hzw hsize
  exact L.inside j ((hj z).mp hz)

end CoincidenceData
end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.CoincidenceData.many_on_component
#print axioms CompactDualSpectrum.GridComparison.P256.CoincidenceData.forced_component
