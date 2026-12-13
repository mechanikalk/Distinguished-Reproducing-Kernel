import NativeCodeEnum

/-! A decision at each index tells us whether to stop. Existence of a
successful test proves termination, without providing a selected index. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile

private def NextMiss (P : Nat → Prop) (m n : Nat) := m=n.succ ∧ ¬ P n

private theorem stops_at {P : Nat → Prop} (n k : Nat) (hit : P (n+k)) : Acc (NextMiss P) n := by
  induction k generalizing n with
  | zero => exact .intro n (fun _ g => False.elim (g.2 hit))
  | succ k ih =>
    apply Acc.intro
    rintro _ ⟨rfl,_⟩
    apply ih
    rw [Nat.succ_add]
    exact hit

private theorem at_zero {P : Nat → Prop} (hit : ∃ n, P n) : Acc (NextMiss P) 0 := by
  obtain ⟨n,h⟩ := hit
  exact stops_at 0 n (by rw [Nat.zero_add]; exact h)

def search_index (P : Nat → Prop) (d : ∀ n, Decidable (P n)) (hit : ∃ n, P n) :
    {m : Nat // P m} :=
  WellFounded.fixF (r := NextMiss P) (C := fun _ => {m : Nat // P m})
    (fun n rest => match d n with
      | .isTrue yes => ⟨n,yes⟩
      | .isFalse no => rest n.succ ⟨rfl,no⟩) 0 (at_zero hit)

def search_code (P : GaussianCode → Prop) (d : ∀ z, Decidable (P z)) (hit : ∃ z, P z) :
    {z : GaussianCode // P z} :=
  let m := search_index (fun n => P (readCode n)) (fun n => d (readCode n)) (by
    obtain ⟨z,v⟩ := hit
    exact ⟨codeIndex z,Eq.mpr (congrArg P (read_index z)) v⟩)
  ⟨readCode m.val,m.property⟩

theorem search_codes (P : Nat → GaussianCode → Prop) (d : ∀ n z, Decidable (P n z))
    (ok : ∀ n, ∃ z, P n z) : ∃ C : Nat → GaussianCode, ∀ n, P n (C n) :=
  ⟨fun n => (search_code (P n) (d n) (ok n)).val,
   fun n => (search_code (P n) (d n) (ok n)).property⟩

/-- The two nonnegative numerators and the denominator field of a code
can store the indices of three independent codes. -/
theorem search_triples (P : Nat → GaussianCode → GaussianCode → GaussianCode → Prop)
    (d : ∀ n x y z, Decidable (P n x y z)) (ok : ∀ n, ∃ x y z, P n x y z) :
    ∃ A B C : Nat → GaussianCode, ∀ n, P n (A n) (B n) (C n) := by
  let test (n : Nat) (w : GaussianCode) :=
    P n (readCode w.re.toNat) (readCode w.im.toNat) (readCode w.den)
  have hit (n : Nat) : ∃ w, test n w := by
    obtain ⟨x,y,z,g⟩ := ok n
    refine ⟨⟨.ofNat (codeIndex x),.ofNat (codeIndex y),codeIndex z⟩,?_⟩
    change P n (readCode (codeIndex x)) (readCode (codeIndex y)) (readCode (codeIndex z))
    rw [read_index,read_index,read_index]
    exact g
  obtain ⟨W,hW⟩ := search_codes test
    (fun n w => d n (readCode w.re.toNat) (readCode w.im.toNat) (readCode w.den)) hit
  exact ⟨fun n => readCode (W n).re.toNat,fun n => readCode (W n).im.toNat,
    fun n => readCode (W n).den,hW⟩

variable {X : Type} {Q : X → X → Prop} {e f i : X}

/-- The decision test is only needed on the realized codes. -/
theorem search_points (h : Three Q e f i) (F : GaussianCode → X)
    (realize : ∀ z, PointEncoded Q e f i z (F z)) (P : Nat → X → Prop)
    (d : ∀ n z, Decidable (P n (F z)))
    (ok : ∀ n, ∃ x, (∃ z, PointEncoded Q e f i z x) ∧ P n x) :
    ∃ U : Nat → X, ∃ C : Nat → GaussianCode, ∀ n,
      PointEncoded Q e f i (C n) (U n) ∧ P n (U n) := by
  have hit (n : Nat) : ∃ z, P n (F z) := by
    obtain ⟨_,⟨z,g⟩,test⟩ := ok n
    exact ⟨z,h.code_unique g (realize z) ▸ test⟩
  obtain ⟨C,t⟩ := search_codes (fun n z => P n (F z)) d hit
  exact ⟨fun n => F (C n),C,fun n => ⟨realize _,t n⟩⟩

#print axioms search_index
#print axioms search_code
#print axioms search_codes
#print axioms search_triples
#print axioms search_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile
