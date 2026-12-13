import PrimeFamilyKernel
import PrimeFamilyOrder
import PrimeFamilyAngles
import Mathlib.GroupTheory.OrderOfElement

/-!
# An exact classifier for the norm-one action at all precisions

Once the modulus is at least 27, the cubed multiplier generates the
entire kernel of reduction on the norm-one group. Thus all further
precision adds positions in cycles but no new angular labels.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.Hesse.Family

section
variable {R : Type*} [CommRing R]

theorem P_mul (a b c d : R) :
    P a b * P c d = P (a*c-3*b*d) (a*d+b*c) := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [P] <;> ring

theorem phase_one : Phase (1 : Mat R) := by
  refine ⟨⟨1,0,?_⟩,Matrix.det_one⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P]

theorem Phase.mul {M N : Mat R} (h : Phase M) (g : Phase N) : Phase (M*N) := by
  refine ⟨?_, by rw [Matrix.det_mul,h.2,g.2,one_mul]⟩
  obtain ⟨a,b,rfl⟩ := h.1
  obtain ⟨c,d,rfl⟩ := g.1
  exact ⟨_,_,P_mul a b c d⟩

theorem Phase.pow {M : Mat R} (h : Phase M) (n : ℕ) : Phase (M^n) := by
  induction n with
  | zero => rw [pow_zero]; exact phase_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Phase.adj {M : Mat R} (h : Phase M) : Phase M.adjugate := by
  refine ⟨?_, by rw [Matrix.det_adjugate,h.2,one_pow]⟩
  obtain ⟨a,b,rfl⟩ := h.1
  refine ⟨a,-b,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P,Matrix.adjugate_fin_two]

theorem Phase.adj_mul {M : Mat R} (h : Phase M) : M.adjugate * M = 1 := by
  rw [Matrix.adjugate_mul,h.2,one_smul]

end

variable {m : ℕ}

abbrev Fiber (m : ℕ) := {M : Mat (Layer m) // Phase M ∧ (mod27 m).mapMatrix M = 1}

theorem generated_kernel {L : Mat (Layer m)} (hL : Phase L)
    (ho : orderOf L = 3^(m+1)) (hc : (mod27 m).mapMatrix L ^ 3 = 1)
    (U : Mat (Layer m)) (hu : Phase U) (hr : (mod27 m).mapMatrix U = 1) :
    ∃ k : ℕ, k < 3^m ∧ U = (L^3)^k := by
  have hc' : (mod27 m).mapMatrix (L^3) = 1 := by rw [map_pow,hc]
  have hor : orderOf (L^3) = 3^m := by
    rw [orderOf_pow_of_dvd (by decide : 3 ≠ 0) (by rw [ho]; simp [pow_succ]),
      ho, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 3)]
  let f : Fin (3^m) → Fiber m := fun i =>
    ⟨(L^3)^i.val,(hL.pow 3).pow _,by rw [map_pow,hc',one_pow]⟩
  have hi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := L^3)
    · rw [Set.mem_Iio,hor]; exact i.isLt
    · rw [Set.mem_Iio,hor]; exact j.isLt
    · exact congrArg Subtype.val h
  have he : Function.Bijective f := by
    refine (Nat.bijective_iff_injective_and_card _).mpr
      ⟨hi,le_antisymm (Nat.card_le_card_of_injective f hi) ?_⟩
    rw [Nat.card_fin]
    exact kernel_bound m
  obtain ⟨k,hk⟩ := he.2 ⟨U,hu,hr⟩
  exact ⟨k.val,k.isLt,congrArg Subtype.val hk.symm⟩

/-- Exact at every finite level 3^(m+3). At infinite precision the
quantifiers are "for every m there exists n", i.e. orbit closure. -/
theorem same_cycle_iff_mod27 {L A B : Mat (Layer m)} (hL : Phase L)
    (ho : orderOf L = 3^(m+1)) (hc : (mod27 m).mapMatrix L ^ 3 = 1)
    (ha : Phase A) (hb : Phase B) :
    (∃ n : ℕ, L^n * A = B) ↔
      (∃ i : ℕ, (mod27 m).mapMatrix L ^ i * (mod27 m).mapMatrix A =
        (mod27 m).mapMatrix B) := by
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n, by rw [map_mul,map_pow]⟩
  rintro ⟨i,hi⟩
  let V := L^i * A
  have hv : Phase V := (hL.pow i).mul ha
  have he : (mod27 m).mapMatrix V = (mod27 m).mapMatrix B := by
    rw [show V = L^i * A from rfl,map_mul,map_pow,hi]
  have he' : (mod27 m).mapMatrix (B * V.adjugate) = 1 := by
    rw [map_mul, ← he, ← map_mul, Matrix.mul_adjugate, hv.2, one_smul, map_one]
  obtain ⟨k,_,hk⟩ := generated_kernel hL ho hc _ (hb.mul hv.adj) he'
  refine ⟨3*k+i, ?_⟩
  rw [pow_add L,pow_mul L,← hk, mul_assoc (B * V.adjugate)]
  change B * V.adjugate * V = B
  rw [mul_assoc,hv.adj_mul,mul_one]

def mark (i : Fin 18) (j : Fin 3) := P (angle27 i j).1 (angle27 i j).2
def mult27 := P lambda27.1 lambda27.2

theorem mark_step (i : Fin 18) (j : Fin 3) :
    mult27 * mark i j = mark i (j+1) := by
  unfold mult27 mark
  rw [P_mul,← cycle_angle27 i j]
  rfl

def shift (j : Fin 3) : ℕ → Fin 3
  | 0 => j
  | k+1 => shift j k + 1

theorem mark_iterate (i : Fin 18) (j : Fin 3) (k : ℕ) :
    mult27 ^ k * mark i j = mark i (shift j k) := by
  induction k with
  | zero => simp [shift]
  | succ k ih => rw [pow_succ',mul_assoc,ih,mark_step,shift]

theorem mark_cycle_iff (i i' : Fin 18) (j j' : Fin 3) :
    (∃ k : ℕ, mult27 ^ k * mark i j = mark i' j') ↔ i = i' := by
  constructor
  · rintro ⟨k,h⟩
    rw [mark_iterate] at h
    have h' := congrArg (fun M : Mat (ZMod 27) => (M 0 0, M 1 0)) h
    exact (unique_angle27 i (shift j k) i' j' h').1
  · rintro rfl
    have h : shift j (j'-j).val = j' :=
      (by decide +kernel : ∀ u v : Fin 3, shift u (v-u).val = v) j j'
    exact ⟨(j'-j).val, by rw [mark_iterate,h]⟩

theorem mult27_cube : mult27 ^ 3 = 1 := by decide +kernel

theorem classify_phase {L A B : Mat (Layer m)} (hL : Phase L)
    (ho : orderOf L = 3^(m+1)) (hr : (mod27 m).mapMatrix L = mult27)
    (ha : Phase A) (hb : Phase B)
    (i i' : Fin 18) (j j' : Fin 3)
    (hA : (mod27 m).mapMatrix A = mark i j) (hB : (mod27 m).mapMatrix B = mark i' j') :
    (∃ n : ℕ, L^n * A = B) ↔ i = i' := by
  rw [same_cycle_iff_mod27 hL ho (by rw [hr,mult27_cube]) ha hb,hr,hA,hB]
  exact mark_cycle_iff _ _ _ _

theorem has_mark {A : Mat (Layer m)} (ha : Phase A) :
    ∃ i : Fin 18, ∃ j : Fin 3, (mod27 m).mapMatrix A = mark i j := by
  obtain ⟨⟨a,b,rfl⟩,hd⟩ := ha
  have hn : norm27 (mod27 m a, mod27 m b) = 1 := by
    rw [P_det] at hd
    simpa [norm27,qNorm,map_ofNat] using congrArg (mod27 m) hd
  obtain ⟨i,j,h⟩ := cover_angle27 _ _ hn
  refine ⟨i,j,?_⟩
  rw [mark,h]
  ext i' j'
  fin_cases i' <;> fin_cases j' <;> simp [RingHom.mapMatrix_apply,P,map_ofNat]

/-- A single label characterizes reachability to every requested
precision. The iterate is allowed to depend on the precision. -/
theorem all_precisions (L A B : ∀ m, Mat (Layer m))
    (hL : ∀ m, Phase (L m)) (ho : ∀ m, orderOf (L m) = 3^(m+1))
    (hr : ∀ m, (mod27 m).mapMatrix (L m) = mult27)
    (ha : ∀ m, Phase (A m)) (hb : ∀ m, Phase (B m))
    (i i' : Fin 18) (j j' : Fin 3)
    (hA : ∀ m, (mod27 m).mapMatrix (A m) = mark i j)
    (hB : ∀ m, (mod27 m).mapMatrix (B m) = mark i' j') :
    (∀ m, ∃ n : ℕ, L m ^ n * A m = B m) ↔ i = i' := by
  have step (m : ℕ) := classify_phase (hL m) (ho m) (hr m) (ha m) (hb m) i i' j j' (hA m) (hB m)
  exact ⟨fun h => (step 0).mp (h 0), fun h m => (step m).mpr h⟩

end CompactDualSpectrum.GridComparison.P256.Hesse.Family

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.P_mul
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.generated_kernel
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.same_cycle_iff_mod27
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.mark_step
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.mark_iterate
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.mark_cycle_iff
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.mult27_cube
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.classify_phase
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.has_mark
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.all_precisions

