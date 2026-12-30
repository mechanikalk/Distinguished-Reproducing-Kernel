import RHLockOps

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

/-- The four entries are 0, 1, a and b, where b = a² = a + 1. -/
inductive Four where
  | z
  | u
  | a
  | b

def fourAdd : Four → Four → Four :=
  Four.rec (motive:=fun _ => Four → Four) (fun y => y)
    (Four.rec (motive:=fun _ => Four) .u .z .b .a)
    (Four.rec (motive:=fun _ => Four) .a .b .z .u)
    (Four.rec (motive:=fun _ => Four) .b .a .u .z)

def fourMul : Four → Four → Four :=
  Four.rec (motive:=fun _ => Four → Four) (fun _ => .z) (fun y => y)
    (Four.rec (motive:=fun _ => Four) .z .a .b .u)
    (Four.rec (motive:=fun _ => Four) .z .b .u .a)

def fourBar : Four → Four :=
  Four.rec (motive:=fun _ => Four) .z .u .b .a

theorem four_dist (x y t : Four) :
    fourMul x (fourAdd y t) = fourAdd (fourMul x y) (fourMul x t) := by
  cases x <;> cases y <;> cases t <;> rfl

def four : Ops Four where
  same := Eq
  zero := .z
  one := .u
  add := fourAdd
  sub := fourAdd
  mul := fourMul
  bar := fourBar
  refl := fun _ => rfl
  symm := fun h => h.symm
  trans := fun h g => h.trans g
  ac := by intro x y p t h g; cases h; cases g; rfl
  sc := by intro x y p t h g; cases h; cases g; rfl
  mc := by intro x y p t h g; cases h; cases g; rfl
  bc := fun h => congrArg fourBar h
  mu := fun _ => rfl
  mz := fun _ => rfl
  az := fun _ => rfl
  za := by intro x; cases x <;> rfl
  sz := by intro x; cases x <;> rfl
  ma := by intro x y t; cases x <;> cases y <;> cases t <;> rfl
  comm := by intro x y; cases x <;> cases y <;> rfl
  dist := four_dist
  diff := four_dist
  invol := by intro x; cases x <;> rfl
  bmul := by intro x y; cases x <;> cases y <;> rfl
  bone := rfl
  bzero := rfl

/-- In characteristic two the norm-one sixth roots are exactly the
    three nonzero elements. -/
theorem four_root (x : Four) : root four x ↔ x ≠ Four.z := by
  constructor
  · intro h hx
    cases hx
    have bad : Four.z = Four.u := h.1
    cases bad
  intro ne
  cases x with
  | z => exact (ne rfl).elim
  | u => exact ⟨rfl,rfl⟩
  | a => exact ⟨rfl,rfl⟩
  | b => exact ⟨rfl,rfl⟩

theorem four_fixed (x : Four) : four.bar x = x ↔ x = Four.z ∨ x = Four.u := by
  constructor
  · intro hx
    cases x with
    | z => exact .inl rfl
    | u => exact .inr rfl
    | a =>
      have bad : Four.b = Four.a := hx
      cases bad
    | b =>
      have bad : Four.a = Four.b := hx
      cases bad
  rintro (rfl|rfl) <;> rfl

/-- The trace of b x and the trace of x extract the two coordinates
    relative to the basis 1,a over the fixed elements. -/
theorem four_basis (x : Four) :
    ∃ p q : Four, four.bar p = p ∧ four.bar q = q ∧
      four.add p (four.mul q Four.a) = x ∧
      ∀ r s : Four, four.bar r = r → four.bar s = s →
        four.add r (four.mul s Four.a) = x → r = p ∧ s = q := by
  let tr := fun y => four.add y (four.bar y)
  have fixed (y : Four) : four.bar (tr y) = tr y := by cases y <;> rfl
  refine ⟨tr (four.mul Four.b x),tr x,fixed _,fixed _,?_,?_⟩
  · cases x <;> rfl
  intro r s hr hs eq
  cases eq
  rcases (four_fixed r).mp hr with h|h <;> cases h <;>
    rcases (four_fixed s).mp hs with g|g <;> cases g <;> exact ⟨rfl,rfl⟩

/-- Complete the field laws in addition to the identities in Ops.
    Conjugation is Frobenius. The fixed subfield has exactly two
    elements and each entry has unique coordinates over it. -/
theorem four_field :
    Four.z ≠ Four.u ∧
    (∀ x y, four.add x y = four.add y x) ∧
    (∀ x y t, four.add (four.add x y) t = four.add x (four.add y t)) ∧
    (∀ x, four.add x x = Four.z) ∧
    (∀ x y, four.sub x y = four.add x y) ∧
    (∀ x, x ≠ Four.z → four.mul x (four.bar x) = Four.u ∧ four.mul (four.bar x) x = Four.u) ∧
    (∀ x y, four.bar (four.add x y) = four.add (four.bar x) (four.bar y)) ∧
    (∀ x, four.bar x = four.mul x x) ∧
    (∀ x, four.bar x = x ↔ x = Four.z ∨ x = Four.u) ∧
    (∀ x, ∃ p q : Four, four.bar p = p ∧ four.bar q = q ∧
      four.add p (four.mul q Four.a) = x ∧
      ∀ r s : Four, four.bar r = r → four.bar s = s →
        four.add r (four.mul s Four.a) = x → r = p ∧ s = q) ∧
    (∀ x : Four, x = .z ∨ x = .u ∨ x = .a ∨ x = .b) := by
  refine ⟨?_,?_,?_,?_,fun _ _ => rfl,?_,?_,?_,four_fixed,four_basis,?_⟩
  · intro h; cases h
  · intro x y; cases x <;> cases y <;> rfl
  · intro x y t; cases x <;> cases y <;> cases t <;> rfl
  · intro x; cases x <;> rfl
  · intro x ne
    have h : four.mul x (four.bar x) = Four.u := ((four_root x).mpr ne).1
    exact ⟨h,Eq.trans (four.comm _ _) h⟩
  · intro x y; cases x <;> cases y <;> rfl
  · intro x; cases x <;> rfl
  intro x
  cases x with
  | z => exact .inl rfl
  | u => exact .inr (.inl rfl)
  | a => exact .inr (.inr (.inl rfl))
  | b => exact .inr (.inr (.inr rfl))

#print axioms Four
#print axioms fourAdd
#print axioms fourMul
#print axioms fourBar
#print axioms four_dist
#print axioms four
#print axioms four_root
#print axioms four_fixed
#print axioms four_basis
#print axioms four_field

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
