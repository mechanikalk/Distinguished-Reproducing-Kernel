/- Construct canonical representatives from codes and a computable equivalence.
   No quotient operation, choice function or normalization of fractions is required. -/
set_option autoImplicit false
namespace Concise.FieldModel.Codes

def search (P : Nat → Prop) (d : ∀ i, Decidable (P i)) :
    (n : Nat) → {k // P k ∧ ∀ j, P j → k ≤ j} ⊕ PLift (∀ j, j < n → ¬ P j)
  | 0 => .inr ⟨fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | n+1 =>
    match search P d n with
    | .inl w => .inl w
    | .inr no =>
      match d n with
      | .isTrue hn => .inl ⟨n,hn,fun j hj => Nat.le_of_not_lt (fun h => no.down j h hj)⟩
      | .isFalse hn => .inr ⟨fun j hj p =>
          (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim
            (fun lt => no.down j lt p) (fun eq => hn (eq ▸ p))⟩

variable (R : Nat → Nat → Prop) (d : ∀ i j, Decidable (R i j))
variable (refl : ∀ i, R i i)

def least (i : Nat) : {k // R i k ∧ ∀ j, R i j → k ≤ j} :=
  match search (R i) (d i) (i+1) with
  | .inl w => w
  | .inr no => False.elim (no.down i (Nat.lt_succ_self i) (refl i))

variable (sym : ∀ i j, R i j → R j i)
variable (tr : ∀ i j k, R i j → R j k → R i k)

include sym tr in
theorem same_code (i j : Nat) :
    (least R d refl i).val = (least R d refl j).val ↔ R i j := by
  obtain ⟨a,ia,ma⟩ := least R d refl i
  obtain ⟨b,jb,mb⟩ := least R d refl j
  constructor
  · intro h
    change a = b at h
    exact tr i b j (h ▸ ia) (sym j b jb)
  intro h
  exact Nat.le_antisymm (ma b (tr i j b h jb)) (mb a (tr j i a (sym i j h) ia))

include sym tr in
theorem stable (i : Nat) :
    (least R d refl (least R d refl i).val).val = (least R d refl i).val :=
  (same_code R d refl sym tr _ _).mpr (sym _ _ (least R d refl i).property.1)

def Rep := {i : Nat // (least R d refl i).val = i}

def normalize (sym : ∀ i j, R i j → R j i) (tr : ∀ i j k, R i j → R j k → R i k)
    (i : Nat) : Rep R d refl :=
  ⟨(least R d refl i).val, stable R d refl sym tr i⟩

theorem normalize_eq (i j : Nat) :
    normalize R d refl sym tr i = normalize R d refl sym tr j ↔ R i j := by
  have h := same_code R d refl sym tr i j
  exact ⟨fun eq => h.mp (congrArg Subtype.val eq),fun r => Subtype.ext (h.mpr r)⟩

theorem normalize_rep (x : Rep R d refl) : normalize R d refl sym tr x.val = x :=
  Subtype.ext x.property

def binary (sym : ∀ i j, R i j → R j i) (tr : ∀ i j k, R i j → R j k → R i k)
    (op : Nat → Nat → Nat) (x y : Rep R d refl) : Rep R d refl :=
  normalize R d refl sym tr (op x.val y.val)

theorem binary_normalize (op : Nat → Nat → Nat)
    (congr : ∀ i j k l, R i j → R k l → R (op i k) (op j l)) (i j : Nat) :
    binary R d refl sym tr op (normalize R d refl sym tr i) (normalize R d refl sym tr j) =
      normalize R d refl sym tr (op i j) :=
  (normalize_eq R d refl sym tr _ _).mpr
    (congr _ _ _ _ (sym _ _ (least R d refl i).property.1)
      (sym _ _ (least R d refl j).property.1))

#print axioms Rep
#print axioms normalize
#print axioms normalize_eq
#print axioms normalize_rep
#print axioms binary
#print axioms binary_normalize
#print axioms search
#print axioms least
#print axioms same_code
#print axioms stable
end Concise.FieldModel.Codes
