import NativeJointGenericSentence

/-! A finite semantic boundary for the currently encoded admission clauses.
The scalar carrier is the five residues, with arithmetic modulo five and
identity involution. The exact native Generated and Admitted propositions
hold with a nonempty index carrier, while a nonzero point has zero star-norm.
This is not a model of the original complex CH2/CP2 realization, nor a claim
about soundness or nonprovability for every native checker rule.
-/
set_option genInjectivity false
namespace Concise.NativeJointAdmissionBoundary
open NativeJointTypedMeaning NativeJointGenericSentence

abbrev F5 := Fin 5

def inverse (x : F5) : F5 :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | _ => 4

def ops : ScalarOps F5 where
  zero := 0
  one := 1
  neg := fun x => Fin.ofNat 5 (5 - x.val)
  add := fun x y => Fin.ofNat 5 (x.val + y.val)
  mul := fun x y => Fin.ofNat 5 (x.val * y.val)
  inv := inverse
  star := fun x => x

/-- All field and involution equations used to describe this finite scalar
example are verified by exhaustive kernel computation, not assumed. -/
theorem additive_associative : ∀ a b c : F5,
    ops.add (ops.add a b) c = ops.add a (ops.add b c) := by decide
theorem additive_commutative : ∀ a b : F5, ops.add a b = ops.add b a := by decide
theorem additive_zero : ∀ a : F5, ops.add ops.zero a = a := by decide
theorem additive_inverse : ∀ a : F5, ops.add (ops.neg a) a = ops.zero := by decide
theorem multiplicative_associative : ∀ a b c : F5,
    ops.mul (ops.mul a b) c = ops.mul a (ops.mul b c) := by decide
theorem multiplicative_commutative : ∀ a b : F5, ops.mul a b = ops.mul b a := by decide
theorem multiplicative_one : ∀ a : F5, ops.mul ops.one a = a := by decide
theorem multiplicative_zero : ∀ a : F5, ops.mul ops.zero a = ops.zero := by decide
theorem distributive : ∀ a b c : F5,
    ops.mul a (ops.add b c) = ops.add (ops.mul a b) (ops.mul a c) := by decide
theorem inverse_zero : ops.inv ops.zero = ops.zero := rfl
theorem inverse_nonzero : ∀ a : F5, a ≠ ops.zero → ops.mul a (ops.inv a) = ops.one := by decide
theorem zero_ne_one : ops.zero ≠ ops.one := by decide
theorem star_identity (a : F5) : ops.star a = a := rfl
theorem star_involutive (a : F5) : ops.star (ops.star a) = a := rfl
theorem star_additive (a b : F5) : ops.star (ops.add a b) = ops.add (ops.star a) (ops.star b) := rfl
theorem star_multiplicative (a b : F5) : ops.star (ops.mul a b) = ops.mul (ops.star a) (ops.star b) := rfl

/-- Unit makes the index quantifier nonvacuous. Its unique section is the
literal empty-row finite linear combination of the native kernel. -/
def state (face : Bool) : State (Scalar := F5) (Index := Unit) :=
  (kernel ops face, (ops.one, ((ops.one, ops.zero), fun _ _ => ops.zero)))

theorem index_nonempty : ∃ i : Unit, i = () := ⟨(), rfl⟩

theorem generated (face : Bool) : Generated ops face (state face) := by
  intro _
  exact ⟨[], rfl⟩

theorem admitted (face : Bool) : Admitted ops face (state face) :=
  ⟨rfl, rfl, rfl⟩

def norm (x : F5 × F5) : F5 :=
  ops.add (ops.mul (ops.star x.1) x.1) (ops.mul (ops.star x.2) x.2)

/-- The exact star-polynomial anisotropy proposition used by conditional
halving, spelled here without importing its complex semantic module. -/
def Anisotropic {Scalar : Type} (s : ScalarOps Scalar) : Prop :=
  ∀ x : Scalar × Scalar,
    s.add (s.mul (s.star x.1) x.1) (s.mul (s.star x.2) x.2) = s.zero →
      x = (s.zero, s.zero)

def isotropicPoint : F5 × F5 := (1, 2)

theorem isotropicPoint_nonzero : isotropicPoint ≠ (ops.zero, ops.zero) := by decide
theorem isotropicPoint_norm_zero : norm isotropicPoint = ops.zero := by decide
theorem diagonal_nonzero : ((ops.one, ops.one) : F5 × F5) ≠ (ops.zero, ops.zero) := by decide
theorem two_nonzero : ops.add ops.one ops.one ≠ ops.zero := by decide

theorem not_anisotropic : ¬ Anisotropic ops :=
  fun h => isotropicPoint_nonzero (h isotropicPoint isotropicPoint_norm_zero)

/-- Both encoded faces admit this explicitly non-null finite scalar state.
The conclusion concerns the exact Generated/Admitted clauses, not the full
intended geometric realization or a native proof-acceptance model. -/
theorem semantic_counterexample (face : Bool) :
    ∃ s : State (Scalar := F5) (Index := Unit),
      Generated ops face s ∧ Admitted ops face s ∧
      (∃ x : F5 × F5, x ≠ (ops.zero, ops.zero) ∧ norm x = ops.zero) ∧
      ¬ Anisotropic ops :=
  ⟨state face, generated face, admitted face,
    ⟨isotropicPoint, isotropicPoint_nonzero, isotropicPoint_norm_zero⟩, not_anisotropic⟩

/-- Even nonnull existence, a nonzero diagonal and 2≠0 cannot fill the
missing anisotropy clause in the current semantic admission specification. -/
theorem admission_nonnull_does_not_entail_anisotropy :
    ¬ (∀ (face : Bool) (s : State (Scalar := F5) (Index := Unit)),
      Generated ops face s → Admitted ops face s →
      (∃ x : F5 × F5, x ≠ (ops.zero, ops.zero)) →
      ((ops.one, ops.one) : F5 × F5) ≠ (ops.zero, ops.zero) →
      ops.add ops.one ops.one ≠ ops.zero → Anisotropic ops) := by
  intro h
  exact not_anisotropic (h true (state true) (generated true) (admitted true)
    ⟨isotropicPoint, isotropicPoint_nonzero⟩ diagonal_nonzero two_nonzero)

end Concise.NativeJointAdmissionBoundary
