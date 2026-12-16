import CanonicalCode
import Coding
import RationalLaws
import SquareInverse

/-! A concrete countable field. The raw fraction (a−b)/d gets the least
    natural code among all triples representing the same value. Thus equality
    on the field is ordinary equality, while the arithmetic proofs can use
    any convenient fraction representatives. -/
set_option autoImplicit false
namespace Concise.FieldModel.Rational

def triples := Listing.prod (Listing.prod Listing.nat Listing.nat) Listing.nat
def encode (x : Raw) := triples.encode ((x.num.a,x.num.b), x.den.pred)
def ofTriple (t : (Nat × Nat) × Nat) : Raw :=
  ⟨⟨t.1.1,t.1.2⟩,t.2.succ,Nat.zero_lt_succ _⟩

def decode (n : Nat) := ofTriple (triples.decode n)

theorem decode_encode (x : Raw) : decode (encode x) = x := by
  unfold encode decode
  rw [triples.back]
  exact Raw.ext rfl (Nat.succ_pred_eq_of_pos x.pos)

def rel (i j : Nat) := Raw.eqv (decode i) (decode j)
def test (i j : Nat) : Decidable (rel i j) := by
  unfold rel Raw.eqv Diff.bal
  exact Nat.decEq _ _

theorem same (i : Nat) : rel i i := Raw.refl _
theorem rev (i j : Nat) : rel i j → rel j i := Raw.symm
theorem join (i j k : Nat) : rel i j → rel j k → rel i k := Raw.trans

def Q := Codes.Rep rel test same
def listing : Listing Q :=
  ⟨fun x => x.val, Codes.normalize rel test same rev join, Codes.normalize_rep _ _ _ _ _⟩

def decideEq (x y : Q) : Decidable (x = y) :=
  match Nat.decEq (listing.encode x) (listing.encode y) with
  | .isTrue h => .isTrue ((listing.back x).symm.trans
      ((congrArg listing.decode h).trans (listing.back y)))
  | .isFalse h => .isFalse (fun k => h (congrArg listing.encode k))

def pack (x : Raw) : Q := listing.decode (encode x)
def unpack (q : Q) : Raw := decode (listing.encode q)

theorem pack_eq (x y : Raw) : pack x = pack y ↔ Raw.eqv x y := by
  have h := Codes.normalize_eq rel test same rev join (encode x) (encode y)
  unfold rel at h
  rw [decode_encode, decode_encode] at h
  exact h

theorem pack_unpack (q : Q) : pack (unpack q) = q := by
  apply Eq.trans _ (listing.back q)
  apply (Codes.normalize_eq rel test same rev join (encode (unpack q)) (listing.encode q)).mpr
  unfold rel
  rw [decode_encode]
  exact Raw.refl _

theorem unpack_pack (x : Raw) : Raw.eqv (unpack (pack x)) x :=
  (pack_eq _ _).mp (pack_unpack _)

def plus (x y : Q) := pack (Raw.plus (unpack x) (unpack y))
def times (x y : Q) := pack (Raw.times (unpack x) (unpack y))
def neg (x : Q) := pack (Raw.opp (unpack x))
def inv (x : Q) := pack (Raw.recip (unpack x))
def nn (x : Q) := (unpack x).num.nn

theorem plus_pack (x y : Raw) : plus (pack x) (pack y) = pack (Raw.plus x y) :=
  (pack_eq _ _).mpr (Raw.plus_congr (unpack_pack x) (unpack_pack y))

theorem times_pack (x y : Raw) : times (pack x) (pack y) = pack (Raw.times x y) :=
  (pack_eq _ _).mpr (Raw.times_congr (unpack_pack x) (unpack_pack y))

theorem neg_pack (x : Raw) : neg (pack x) = pack (Raw.opp x) :=
  (pack_eq _ _).mpr (Raw.opp_congr (unpack_pack x))

theorem nn_pack (x : Raw) (h : x.num.nn) : nn (pack x) :=
  Raw.nn_congr (Raw.symm (unpack_pack x)) h

#print axioms listing
#print axioms decideEq
#print axioms pack_eq
#print axioms unpack_pack
#print axioms plus_pack
#print axioms times_pack
#print axioms neg_pack
#print axioms nn_pack

def frac (a b d : Nat) (hd : 0 < d) : Q := pack ⟨⟨a,b⟩,d,hd⟩

theorem frac_eq (a b d c e f : Nat) (hd : 0 < d) (hf : 0 < f) :
    frac a b d hd = frac c e f hf ↔ a*f+e*d = b*f+c*d :=
  pack_eq ⟨⟨a,b⟩,d,hd⟩ ⟨⟨c,e⟩,f,hf⟩

def view (q : Q) :
    (Σ a : Nat, Σ d : Nat, PLift (0 < d ∧ ∀ hd : 0 < d, q = frac a 0 d hd)) ⊕
    (Σ a : Nat, Σ d : Nat, PLift (0 < a ∧ 0 < d ∧ ∀ hd : 0 < d, q = frac 0 a d hd)) :=
  match Raw.signs (unpack q) with
  | .inl ⟨a,h⟩ => .inl ⟨a, (unpack q).den, ⟨(unpack q).pos, fun _ =>
      (pack_unpack q).symm.trans ((pack_eq _ _).mpr h.down)⟩⟩
  | .inr ⟨a,h⟩ => .inr ⟨a, (unpack q).den, ⟨h.down.1, (unpack q).pos, fun _ =>
      (pack_unpack q).symm.trans ((pack_eq _ _).mpr h.down.2)⟩⟩

theorem times_pos (a d : Nat) (hd : 0 < d) :
    times (frac a 0 d hd) (frac a 0 d hd) = frac (a*a) 0 (d*d) (Nat.mul_pos hd hd) := by
  unfold frac
  rw [times_pack]
  apply congrArg pack
  refine Raw.ext ?_ rfl
  apply Diff.ext
  · rfl
  change a*0+0*a = 0
  rw [Nat.zero_mul, Nat.mul_zero]

theorem times_neg (a d : Nat) (hd : 0 < d) :
    times (frac 0 a d hd) (frac 0 a d hd) = frac (a*a) 0 (d*d) (Nat.mul_pos hd hd) := by
  unfold frac
  rw [times_pack]
  apply congrArg pack
  refine Raw.ext ?_ rfl
  apply Diff.ext
  · exact Nat.zero_add _
  change 0*a+a*0 = 0
  rw [Nat.zero_mul, Nat.mul_zero]

theorem nn_square (q : Q) : nn (times q q) := by
  cases view q with
  | inl w =>
    obtain ⟨a,d,h⟩ := w
    rw [h.down.2 h.down.1, times_pos]
    exact nn_pack _ (Nat.zero_le _)
  | inr w =>
    obtain ⟨a,d,h⟩ := w
    rw [h.down.2.2 h.down.2.1, times_neg]
    exact nn_pack _ (Nat.zero_le _)

#print axioms view
#print axioms nn_square

instance base : Base Q where
  zero := pack Raw.zero
  one := pack Raw.one
  add := plus
  mul := times
  neg := neg
  inv := inv
  add_assoc := by
    intro x y z
    rw [← pack_unpack x, ← pack_unpack y, ← pack_unpack z,
        plus_pack, plus_pack, plus_pack, plus_pack, Raw.plusA]
  add_comm := by
    intro x y
    unfold plus
    rw [Raw.plusC]
  add_zero := by
    intro x
    rw [← pack_unpack x, plus_pack, Raw.plus_zero]
  add_neg := by
    intro x
    rw [← pack_unpack x, neg_pack, plus_pack]
    exact (pack_eq _ _).mpr (Raw.plus_opp _)
  mul_assoc := by
    intro x y z
    rw [← pack_unpack x, ← pack_unpack y, ← pack_unpack z,
        times_pack, times_pack, times_pack, times_pack, Raw.timesA]
  mul_comm := by
    intro x y
    unfold times
    rw [Raw.timesC]
  mul_one := by
    intro x
    rw [← pack_unpack x, times_pack, Raw.times_one]
  mul_add := by
    intro x y z
    rw [← pack_unpack x, ← pack_unpack y, ← pack_unpack z,
        plus_pack, times_pack, times_pack, times_pack, plus_pack]
    exact (pack_eq _ _).mpr (Raw.times_plus _ _ _)
  mul_inv := by
    intro x hx
    have h : ¬ Raw.eqv (unpack x) Raw.zero :=
      fun k => hx ((pack_unpack x).symm.trans ((pack_eq _ _).mpr k))
    apply (pack_eq _ _).mpr
    exact Raw.trans (Raw.times_congr (Raw.refl _) (unpack_pack _)) (Raw.times_recip _ h)
  inv_zero := (pack_eq _ _).mpr (Raw.recip_zero _ (unpack_pack _))
  one_ne_zero := fun h => Raw.one_ne_zero ((pack_eq _ _).mp h)
  dec := decideEq
  pos := nn
  pos_square := nn_square
  pos_add := fun _ _ hx hy => nn_pack _ (Raw.nn_plus hx hy)
  pos_cancel := fun x _ hx hy h =>
    (pack_unpack x).symm.trans ((pack_eq _ _).mpr
      (Raw.nn_cancel_plus hx hy ((pack_eq _ _).mp h)))

theorem sq_pos (a d : Nat) (hd : 0 < d) :
    frac a 0 d hd * frac a 0 d hd = frac (a*a) 0 (d*d) (Nat.mul_pos hd hd) :=
  times_pos a d hd

theorem sq_neg (a d : Nat) (hd : 0 < d) :
    frac 0 a d hd * frac 0 a d hd = frac (a*a) 0 (d*d) (Nat.mul_pos hd hd) :=
  times_neg a d hd

#print axioms Q
#print axioms frac
#print axioms frac_eq
#print axioms base
#print axioms sq_pos
#print axioms sq_neg
end Concise.FieldModel.Rational
