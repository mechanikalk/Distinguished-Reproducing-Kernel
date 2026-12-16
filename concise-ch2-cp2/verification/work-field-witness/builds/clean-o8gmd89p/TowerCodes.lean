import Tower

/- Equality can be checked at any common stage. Embeddings preserve and reflect it. -/
set_option autoImplicit false
namespace Concise.FieldModel.Tower
open Base
variable (T : Tower)

abbrev At (n : Nat) := (T.level n).L.F
def read (n k : Nat) : T.At n := (T.level n).read k
def together (i j : Nat) := index i + index j
theorem left (i j : Nat) : index i ≤ together i j := Nat.le_add_right _ _
theorem right (i j : Nat) : index j ≤ together i j := Nat.le_add_left _ _

def Same (i j : Nat) := T.read (together i j) i = T.read (together i j) j

theorem compare_later {i j n m : Nat} (hi : index i ≤ n) (hj : index j ≤ n)
    (h : n ≤ m) : T.read n i = T.read n j ↔ T.read m i = T.read m j := by
  induction h with
  | refl => exact Iff.rfl
  | @step m h ih =>
    apply ih.trans
    have a : T.read (m+1) i = (T.emb m).send (T.read m i) := T.past m i (Nat.le_trans hi h)
    have b : T.read (m+1) j = (T.emb m).send (T.read m j) := T.past m j (Nat.le_trans hj h)
    rw [a,b]
    exact ⟨congrArg _, (T.emb m).inj⟩

theorem same_at {i j n : Nat} (hi : index i ≤ n) (hj : index j ≤ n) :
    T.Same i j ↔ T.read n i = T.read n j := by
  rcases Nat.le_total (together i j) n with h|h
  · exact T.compare_later (left _ _) (right _ _) h
  · exact (T.compare_later hi hj h).symm

theorem refl (i : Nat) : T.Same i i := rfl

theorem sym (i j : Nat) (h : T.Same i j) : T.Same j i :=
  (T.same_at (right i j) (left i j)).mpr (Eq.symm h)

theorem tr (i j k : Nat) (h : T.Same i j) (g : T.Same j k) : T.Same i k := by
  have a := Nat.le_add_right (together i j) (index k)
  have hi := Nat.le_trans (left i j) a
  have hj := Nat.le_trans (right i j) a
  have hk := Nat.le_add_left (index k) (together i j)
  exact (T.same_at hi hk).mpr (((T.same_at hi hj).mp h).trans ((T.same_at hj hk).mp g))

def decideSame (i j : Nat) : Decidable (T.Same i j) :=
  Base.dec (T.read (together i j) i) (T.read (together i j) j)

def Limit := Codes.Rep T.Same T.decideSame T.refl

def put (i : Nat) : T.Limit := Codes.normalize T.Same T.decideSame T.refl T.sym T.tr i

def key (x : T.Limit) : Nat := x.val

theorem put_key (x : T.Limit) : T.put (T.key x) = x :=
  Codes.normalize_rep T.Same T.decideSame T.refl T.sym T.tr x

theorem put_eq (i j : Nat) : T.put i = T.put j ↔ T.Same i j :=
  Codes.normalize_eq T.Same T.decideSame T.refl T.sym T.tr i j

theorem key_eq (x y : T.Limit) : T.key x = T.key y ↔ x = y :=
  ⟨fun e => (T.put_key x).symm.trans ((congrArg T.put e).trans (T.put_key y)),congrArg _⟩

def dec (x y : T.Limit) : Decidable (x=y) :=
  match Nat.decEq (T.key x) (T.key y) with
  | .isTrue eq => .isTrue ((T.key_eq x y).mp eq)
  | .isFalse ne => .isFalse (fun h => ne ((T.key_eq x y).mpr h))

def atStage (n : Nat) (x : T.At n) : T.Limit := T.put (code (T.level n).L n x)

theorem at_inj (n : Nat) {x y : T.At n} (h : T.atStage n x = T.atStage n y) : x=y := by
  have eq := (T.same_at (Nat.le_of_eq (index_code _ n x)) (Nat.le_of_eq (index_code _ n y))).mp
    ((T.put_eq _ _).mp h)
  exact (T.home n x).symm.trans (eq.trans (T.home n y))

theorem read_put {k n : Nat} (h : index k ≤ n) :
    T.atStage n (T.read n k) = T.put k :=
  (T.put_eq _ _).mpr ((T.same_at (Nat.le_of_eq (index_code _ n _)) h).mpr (T.home n _))

theorem read_key (x : T.Limit) {n : Nat} (h : index (T.key x) ≤ n) :
    T.atStage n (T.read n (T.key x)) = x :=
  (T.read_put h).trans (T.put_key x)

theorem embed_next (n : Nat) (x : T.At n) :
    T.atStage (n+1) ((T.emb n).send x) = T.atStage n x := by
  let k := code (T.level n).L n x
  have h : index k ≤ n := Nat.le_of_eq (index_code _ _ _)
  have eq : T.read (n+1) k = (T.emb n).send x :=
    (T.past n _ h).trans (congrArg (T.emb n).send (T.home n x))
  exact (congrArg (T.atStage (n+1)) eq.symm).trans (T.read_put (Nat.le.step h))

#print axioms put_eq
#print axioms at_inj
#print axioms read_key
#print axioms embed_next
end Concise.FieldModel.Tower
