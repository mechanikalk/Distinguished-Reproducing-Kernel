import ModelRationals

/-! An increasing sequence of fields with explicit representatives in the union. -/

set_option autoImplicit false
set_option genInjectivity false

/- A stage retains the readings of all earlier codes. A request numbered n
   adjoins a square root of one plus the square of the value of code n. -/
namespace Concise.FieldModel
open Base

structure Level where
  F : Type
  field : Base F
  roots : @Roots F field
  listing : Listing F

instance (L : Level) : Base L.F := L.field
instance (L : Level) : Roots L.F := L.roots

def code (L : Level) (n : Nat) (x : L.F) : Nat := pair n (L.listing.encode x)
def index (k : Nat) := (split k).1

theorem index_code (L : Level) (n : Nat) (x : L.F) : index (code L n x) = n :=
  congrArg Prod.fst (split_pair n (L.listing.encode x))

theorem index_le (k : Nat) : index k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k h =>
    change (advance (split k)).1 ≤ k+1
    change (split k).1 ≤ k at h
    generalize split k = v at h ⊢
    rcases v with ⟨a,_|b⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ h

structure Stage where
  L : Level
  read : Nat → L.F

structure Tower where
  level : Nat → Stage
  emb : ∀ n, Emb (level n).L.F (level (n+1)).L.F
  home : ∀ n x, (level n).read (code (level n).L n x) = x
  past : ∀ n k, index k ≤ n → (level (n+1)).read k = (emb n).send ((level n).read k)
  adjoin : ∀ n, ∃ y, y * y = (emb n).send (𝟙 + (level n).read n * (level n).read n)

def Emb.ident {F : Type} [Base F] : Emb F F :=
  ⟨id,fun h => h,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩

end Concise.FieldModel

/- Equality can be checked at any common stage. Embeddings preserve and reflect it. -/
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

end Concise.FieldModel.Tower

/- Every operation is computed at a finite stage containing its arguments.
   Its value in the union is independent of that stage. -/
namespace Concise.FieldModel.Tower
open Base
variable (T : Tower)

abbrev Op := ∀ n, T.At n → T.At n → T.At n

def Compatible (op : T.Op) :=
  ∀ n x y, op (n+1) ((T.emb n).send x) ((T.emb n).send y) =
    (T.emb n).send (op n x y)

def applyAt (op : T.Op) (n : Nat) (a b : Nat) :=
  T.atStage n (op n (T.read n a) (T.read n b))

def combine (op : T.Op) (x y : T.Limit) :=
  T.applyAt op (together (T.key x) (T.key y)) (T.key x) (T.key y)

theorem later {op : T.Op} (co : T.Compatible op) {n m a b : Nat}
    (ha : index a ≤ n) (hb : index b ≤ n) (h : n ≤ m) :
    T.applyAt op m a b = T.applyAt op n a b := by
  induction h with
  | refl => rfl
  | @step m h ih =>
    apply Eq.trans _ ih
    have ea : T.read (m+1) a = (T.emb m).send (T.read m a) := T.past m _ (Nat.le_trans ha h)
    have eb : T.read (m+1) b = (T.emb m).send (T.read m b) := T.past m _ (Nat.le_trans hb h)
    unfold applyAt
    rw [ea,eb,co,T.embed_next]

theorem combine_at {op : T.Op} (co : T.Compatible op) (x y : T.Limit) {n : Nat}
    (hx : index (T.key x) ≤ n) (hy : index (T.key y) ≤ n) :
    T.combine op x y = T.applyAt op n (T.key x) (T.key y) := by
  rcases Nat.le_total n (together (T.key x) (T.key y)) with h|h
  · exact T.later co hx hy h
  · exact (T.later co (left _ _) (right _ _) h).symm

theorem at_op_later {op : T.Op} (co : T.Compatible op) {n m : Nat}
    (x y : T.At n) (h : n ≤ m) :
    ∃ a b : T.At m, T.atStage m a = T.atStage n x ∧ T.atStage m b = T.atStage n y ∧
      T.atStage m (op m a b) = T.atStage n (op n x y) := by
  induction h with
  | refl => exact ⟨x,y,rfl,rfl,rfl⟩
  | @step m h ih =>
    obtain ⟨a,b,ha,hb,k⟩ := ih
    exact ⟨_,_,(T.embed_next m a).trans ha,(T.embed_next m b).trans hb,
      (congrArg (T.atStage _) (co m a b)).trans ((T.embed_next _ _).trans k)⟩

theorem at_op {op : T.Op} (co : T.Compatible op) (n : Nat) (x y : T.At n) :
    T.combine op (T.atStage n x) (T.atStage n y) = T.atStage n (op n x y) := by
  let a := T.atStage n x
  let b := T.atStage n y
  let m := together (T.key a) (T.key b) + n
  have q : together (T.key a) (T.key b) ≤ m := Nat.le_add_right _ _
  have ha := Nat.le_trans (left _ _) q
  have hb := Nat.le_trans (right _ _) q
  obtain ⟨u,v,hu,hv,s⟩ := T.at_op_later co x y (show n ≤ m from Nat.le_add_left _ _)
  have i := T.at_inj _ ((T.read_key a ha).trans hu.symm)
  have j := T.at_inj _ ((T.read_key b hb).trans hv.symm)
  apply (T.combine_at co a b ha hb).trans
  unfold applyAt
  rw [i,j]
  exact s

def zero : T.Limit := T.atStage 0 𝟘

theorem zero_at (n : Nat) : T.zero = T.atStage n 𝟘 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans ((T.embed_next n 𝟘).symm.trans
      (congrArg (T.atStage (n+1)) (T.emb n).zero))

def one : T.Limit := T.atStage 0 𝟙

theorem one_at (n : Nat) : T.one = T.atStage n 𝟙 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans ((T.embed_next n 𝟙).symm.trans
      (congrArg (T.atStage (n+1)) (T.emb n).one))

def add := T.combine (fun _ a b => a+b)

theorem at_add (n : Nat) (x y : T.At n) :
    T.add (T.atStage n x) (T.atStage n y) = T.atStage n (x+y) :=
  T.at_op (op:=fun _ a b => a+b) (fun m a b => ((T.emb m).add a b).symm) n x y

def mul := T.combine (fun _ a b => a*b)

theorem at_mul (n : Nat) (x y : T.At n) :
    T.mul (T.atStage n x) (T.atStage n y) = T.atStage n (x*y) :=
  T.at_op (op:=fun _ a b => a*b) (fun m a b => ((T.emb m).mul a b).symm) n x y

def neg (x : T.Limit) := T.combine (fun _ a _ => -a) x x

theorem at_neg (n : Nat) (x : T.At n) :
    T.neg (T.atStage n x) = T.atStage n (-x) :=
  T.at_op (op:=fun _ a _ => -a) (fun m a _ => ((T.emb m).neg a).symm) n x x

def inv (x : T.Limit) := T.combine (fun _ a _ => Base.inv a) x x

theorem at_inv (n : Nat) (x : T.At n) :
    T.inv (T.atStage n x) = T.atStage n (Base.inv x) :=
  T.at_op (op:=fun _ a _ => Base.inv a) (fun m a _ => ((T.emb m).inv a).symm) n x x

theorem represent (x : T.Limit) : ∃ n a, T.atStage n a = x :=
  ⟨_,_,T.read_key x (index_le _)⟩

theorem represent2 (x y : T.Limit) : ∃ n a b, T.atStage n a = x ∧ T.atStage n b = y :=
  ⟨_,_,_,T.read_key x (left _ (T.key y)),T.read_key y (right _ _)⟩

theorem represent3 (x y z : T.Limit) :
    ∃ n a b c, T.atStage n a = x ∧ T.atStage n b = y ∧ T.atStage n c = z := by
  have h := Nat.le_add_right (together (T.key x) (T.key y)) (index (T.key z))
  exact ⟨_,_,_,_,T.read_key x (Nat.le_trans (left _ _) h),T.read_key y (Nat.le_trans (right _ _) h),
    T.read_key z (Nat.le_add_left _ _)⟩

end Concise.FieldModel.Tower

/- Transfer the field laws to the common carrier. Only a finite number of
   arguments occur in each identity, so they may all be read in one field. -/
namespace Concise.FieldModel.Tower
open Base
variable (T : Tower)

theorem add_assoc (x y z : T.Limit) :
    T.add (T.add x y) z = T.add x (T.add y z) := by
  obtain ⟨n,a,b,c,rfl,rfl,rfl⟩ := T.represent3 x y z
  rw [T.at_add,T.at_add,T.at_add,T.at_add,addA]

theorem add_comm (x y : T.Limit) : T.add x y = T.add y x := by
  obtain ⟨n,a,b,rfl,rfl⟩ := T.represent2 x y
  rw [T.at_add,T.at_add,addC]

theorem add_zero (x : T.Limit) : T.add x T.zero = x := by
  obtain ⟨n,a,rfl⟩ := T.represent x
  rw [T.zero_at n,T.at_add,add0]

theorem add_neg (x : T.Limit) : T.add x (T.neg x) = T.zero := by
  obtain ⟨n,a,rfl⟩ := T.represent x
  rw [T.zero_at n,T.at_neg,T.at_add,addN]

theorem mul_assoc (x y z : T.Limit) :
    T.mul (T.mul x y) z = T.mul x (T.mul y z) := by
  obtain ⟨n,a,b,c,rfl,rfl,rfl⟩ := T.represent3 x y z
  rw [T.at_mul,T.at_mul,T.at_mul,T.at_mul,mulA]

theorem mul_comm (x y : T.Limit) : T.mul x y = T.mul y x := by
  obtain ⟨n,a,b,rfl,rfl⟩ := T.represent2 x y
  rw [T.at_mul,T.at_mul,mulC]

theorem mul_one (x : T.Limit) : T.mul x T.one = x := by
  obtain ⟨n,a,rfl⟩ := T.represent x
  rw [T.one_at n,T.at_mul,mul1]

theorem mul_add (x y z : T.Limit) :
    T.mul x (T.add y z) = T.add (T.mul x y) (T.mul x z) := by
  obtain ⟨n,a,b,c,rfl,rfl,rfl⟩ := T.represent3 x y z
  rw [T.at_add,T.at_mul,T.at_mul,T.at_mul,T.at_add,mulD]

theorem mul_inv (x : T.Limit) (h : x ≠ T.zero) : T.mul x (T.inv x) = T.one := by
  obtain ⟨n,a,rfl⟩ := T.represent x
  have m : a ≠ 𝟘 := fun e => h ((congrArg (T.atStage n) e).trans (T.zero_at n).symm)
  rw [T.at_inv,T.at_mul,mulI m,T.one_at n]

theorem one_ne_zero : T.one ≠ T.zero :=
  fun h => Base.one_ne_zero (T.at_inj 0 h)

theorem square_zero {F : Type} [Base F] {x : F} (h : x*x = 𝟘) : x = 𝟘 := by
  cases Base.dec x 𝟘 with
  | isTrue p => exact p
  | isFalse p =>
    have e : (x*x)*Base.inv x = 𝟘 := (congrArg (· * Base.inv x) h).trans (Base.zero_mul _)
    rw [mulA,mulI p,mul1] at e
    exact e

theorem aniso (x y : T.Limit) (h : T.add (T.mul x x) (T.mul y y) = T.zero) :
    x=T.zero ∧ y=T.zero := by
  obtain ⟨n,a,b,rfl,rfl⟩ := T.represent2 x y
  rw [T.at_mul,T.at_mul,T.at_add,T.zero_at n] at h
  have eq := T.at_inj n h
  have u := square_zero (Base.pos_cancel _ _ (Base.pos_square a) (Base.pos_square b) eq)
  have v := square_zero (Base.pos_cancel _ _ (Base.pos_square b) (Base.pos_square a)
    ((addC _ _).trans eq))
  rw [T.zero_at n,u,v]
  exact ⟨rfl,rfl⟩

/- Every code is already live at its own index. Hence the element requested
   for this step is exactly the one represented by that code. -/
theorem root_one_add (x : T.Limit) :
    ∃ y, T.mul y y = T.add T.one (T.mul x x) := by
  let n := T.key x
  let a := T.read n n
  have e : T.atStage n a = x := T.read_key x (index_le _)
  obtain ⟨y,m⟩ := T.adjoin n
  refine ⟨T.atStage (n+1) y,?_⟩
  apply (T.at_mul _ _ _).trans
  apply (congrArg (T.atStage _) m).trans
  apply (T.embed_next n (𝟙+a*a)).trans
  exact ((congrArg (T.add T.one) (congrArg (fun w => T.mul w w) e.symm)).trans
    ((congrArg (T.add T.one) (T.at_mul _ _ _)).trans
      ((congrArg (fun u => T.add u (T.atStage n (a*a))) (T.one_at n)).trans
        (T.at_add _ _ _)))).symm

theorem square_product (x y : T.Limit) :
    T.mul (T.mul x y) (T.mul x y) = T.mul (T.mul x x) (T.mul y y) := by
  rw [T.mul_assoc,T.mul_assoc,← T.mul_assoc y,T.mul_comm y x,T.mul_assoc]

theorem pyth (x y : T.Limit) :
    ∃ t, T.mul t t = T.add (T.mul x x) (T.mul y y) := by
  cases T.dec x T.zero with
  | isTrue e =>
    subst x
    refine ⟨y,?_⟩
    obtain ⟨n,a,rfl⟩ := T.represent y
    rw [T.zero_at n,T.at_mul,T.at_mul,T.at_add,Base.zero_mul,Base.zero_add]
  | isFalse e =>
    let q := T.mul y (T.inv x)
    have k : T.mul x q = y := by
      unfold q
      rw [← T.mul_assoc,T.mul_comm x y,T.mul_assoc,T.mul_inv x e,T.mul_one]
    obtain ⟨u,h⟩ := T.root_one_add q
    refine ⟨T.mul x u,?_⟩
    rw [T.square_product,h,T.mul_add,T.mul_one,← T.square_product x q,k]

end Concise.FieldModel.Tower
