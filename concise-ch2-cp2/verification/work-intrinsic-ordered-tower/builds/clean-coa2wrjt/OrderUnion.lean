import OrderTower
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]

/- Compare the intrinsic sign of two readings after moving to a
   common stage. A reading can always be recovered from its own key. -/
def nonneg (x : series.Limit) : Prop :=
  pos (series.read (index (series.key x)) (series.key x))

def decNonneg (x : series.Limit) : Decidable (nonneg x) :=
  (ordering (index (series.key x))).dec (series.read _ (series.key x))

theorem preserve {n m : Nat} (le : n ≤ m) (a : series.At n) :
    ∃ b : series.At m, series.atStage m b = series.atStage n a ∧ (Base.pos b ↔ Base.pos a) := by
  induction le with
  | refl => exact ⟨a,rfl,Iff.rfl⟩
  | @step m _ ih =>
    obtain ⟨b,eq,pos⟩ := ih
    exact ⟨_,(series.embed_next m b).trans eq,(reflects m b).trans pos⟩

/- Compare any representative and the canonical reading in a common stage. -/
theorem sign_at (n : Nat) (a : series.At n) :
    nonneg (series.atStage n a) ↔ Base.pos a := by
  let x := series.atStage n a
  let m := index (series.key x)
  obtain ⟨b,eb,pb⟩ := preserve (Nat.le_add_right n m) a
  obtain ⟨c,ec,pc⟩ := preserve (Nat.le_add_left m n) (series.read m (series.key x))
  have eq := series.at_inj (n+m) ((ec.trans (series.read_key x (Nat.le_refl m))).trans eb.symm)
  exact pc.symm.trans (eq.symm ▸ pb)

/- The code n of x is already active at stage n. The request at
   that very stage handles x, including when x was born earlier. -/
theorem root_iff (x : series.Limit) :
    nonneg x ↔ ∃ y, series.mul y y = x := by
  constructor
  · intro hx
    let n := series.key x
    let a := series.read n n
    have eq : series.atStage n a = x := series.read_key x (index_le _)
    have p := (sign_at n a).mp (eq.symm ▸ hx)
    obtain ⟨y,hy⟩ := positive_root n p
    refine ⟨series.atStage (n+1) y,?_⟩
    exact (series.at_mul _ _ _).trans ((congrArg (series.atStage _) hy).trans
      ((series.embed_next n a).trans eq))
  rintro ⟨y,rfl⟩
  obtain ⟨n,a,rfl⟩ := series.represent y
  rw [series.at_mul]
  exact (sign_at n _).mpr (pos_square a)

theorem both_signs (x : series.Limit) : nonneg x ∨ nonneg (series.neg x) := by
  obtain ⟨n,a,rfl⟩ := series.represent x
  rw [series.at_neg]
  exact ((ordering n).total a).imp (sign_at n a).mpr (sign_at n (-a)).mpr

def number : Nat → series.Limit :=
  Nat.rec (motive := fun _ => series.Limit) series.zero (fun _ a => series.add a series.one)

theorem number_at (m n : Nat) :
    number n = series.atStage m (numeral (series.At m) n) := by
  induction n with
  | zero => exact series.zero_at m
  | succ n ih =>
    change series.add (number n) series.one = _
    rw [ih,series.one_at m,series.at_add]
    rfl

theorem bounded_above (x : series.Limit) :
    ∃ n, nonneg (series.add (number n) (series.neg x)) := by
  obtain ⟨m,a,rfl⟩ := series.represent x
  obtain ⟨n,h⟩ := finite_bound m a
  refine ⟨n,?_⟩
  rw [number_at m,series.at_neg,series.at_add]
  exact (sign_at m _).mpr h

#print axioms root_iff
#print axioms decNonneg
#print axioms both_signs
#print axioms bounded_above
end Concise.FieldModel.Ordered
