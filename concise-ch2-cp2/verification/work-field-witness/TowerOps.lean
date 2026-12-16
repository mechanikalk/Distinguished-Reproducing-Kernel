import TowerCodes

/- Every operation is computed at a finite stage containing its arguments.
   Its value in the union is independent of that stage. -/
set_option autoImplicit false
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

#print axioms at_op
#print axioms at_add
#print axioms at_mul
#print axioms at_inv
#print axioms represent3
end Concise.FieldModel.Tower
