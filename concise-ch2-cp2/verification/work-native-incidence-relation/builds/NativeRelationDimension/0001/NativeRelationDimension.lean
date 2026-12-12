import NativeIncidenceSolution

/-! The entering relation can be any proposition on two chart points.
Neither a numerical kernel nor a power profile occurs in the tests. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1700000
namespace Concise.NativeRelationSelection
open NativeSelection NativeCompletedScalarAlgebra
open NativeReturnObservations (Readings readings_iff)
open NativeIncidence (line)
variable {m : Nat}

abbrev Relation (m : Nat) := Vec m → Vec m → Prop

def orthogonal (x y : Vec m) : Prop := 1+overlap x y=0

def returned (u v : Vec m) (P : Relation m) : Relation m :=
  fun x y => P (generator u v x) (generator u v y)

def First (u v : Vec m) (P : Relation m) : Prop :=
  (∀ x y, returned u v P x y ↔ orthogonal x y) ∧ returned u v P (line u v 1) u

def Stable (u v : Vec m) (P : Relation m) : Prop :=
  First u v P ∧ ∀ x y, returned u v (returned u v P) x y ↔ returned u v P x y

theorem orthogonal_line (u v : Vec m) : orthogonal (line u v 1) u ↔ Readings u v := by
  rw [← NativeIncidence.single_probe u v 1 star_one (Ne.symm zero_ne_one),
    NativeIncidence.incident_eq]
  unfold orthogonal
  rw [NativeIncidence.line_overlap]

theorem readings {u v : Vec m} {P : Relation m} (h : First u v P) : Readings u v :=
  (orthogonal_line _ _).mp ((h.1 _ _).mp h.2)

theorem separates {u v : Vec m} {P : Relation m} (h : First u v P) (x : Vec m)
    (hx : generator u v x=zeroVec m) : x=zeroVec m := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨y,hy⟩ := dual_probe x hne
  have ho : orthogonal (smul (-1) x) y := by
    unfold orthogonal
    rw [overlap_smul_left,hy]
    grind only
  have hz : generator u v (zeroVec m)=zeroVec m := by
    funext i
    simp only [generator,overlap_zero,zeroVec]
    grind only
  have hs : generator u v (smul (-1) x)=generator u v (zeroVec m) := by
    rw [generator_smul,hx,hz]
    funext i
    unfold smul zeroVec
    grind only
  have hp := (h.1 _ _).mpr ho
  unfold returned at hp
  rw [hs] at hp
  have ha := (h.1 (zeroVec m) y).mp hp
  unfold orthogonal at ha
  rw [overlap_zero] at ha
  exact zero_ne_one (by grind only)

theorem dimension {u v : Vec m} {P : Relation m} (h : First u v P) : m=2 := by
  obtain ⟨ht,hn⟩ := (readings_iff _ _).mp (readings h)
  match m with
  | 0 => exact False.elim (zero_ne_one hn)
  | 1 =>
    rw [null_in_one u v ht,overlap_zero] at hn
    exact False.elim (zero_ne_one hn)
  | 2 => rfl
  | n+3 =>
    obtain ⟨x,hx,he⟩ := null_above_two n u v ht
    exact False.elim (hx (separates h x he))

theorem distinct {u v : Vec m} {P : Relation m} (h : First u v P) :
    (∀ t, returned u v P (line u v t) u) ∧ ¬ returned u v P (zeroVec m) u := by
  constructor
  · intro t
    apply (h.1 _ _).mpr
    unfold orthogonal
    rw [NativeIncidence.line_overlap]
    exact (NativeIncidence.incident_eq _ _ _).mp (NativeIncidence.whole_line u v (readings h) t)
  · intro hp
    have he := (h.1 _ _).mp hp
    unfold orthogonal at he
    rw [overlap_zero] at he
    exact zero_ne_one (by grind only)

end Concise.NativeRelationSelection
