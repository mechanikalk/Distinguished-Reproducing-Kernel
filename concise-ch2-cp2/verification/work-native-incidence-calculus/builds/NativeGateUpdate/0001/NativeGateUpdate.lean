import NativeClosureProof
import NativePlanePowers

/-! One simultaneous step of a finite implication table. The relation
uses two marked points and the incidence gates. The table supplies the
wiring. Address equality and seed membership select the constant inputs. -/
set_option genInjectivity false
namespace Concise.NativeGateUpdate
open NativeClosureProof NativeIncidencePlane
variable {X : Type}

def update (T : Table) (xs : List Nat) (b : Nat → Bool) (i : Nat) : Bool :=
  decide (i ∈ xs) || T.any (fun r => decide (r.2=i) && r.1.all b)

/-- Turn an address comparison into a point on the marked line. -/
def TestBit (P : X → X → Prop) (e : X) (A : Prop) (z : X) : Prop :=
  (A ∧ z=e) ∨ (¬A ∧ Origin P z)

def Premises (P : X → X → Prop) (e f : X) (q : Nat → X) : List Nat → X → Prop
  | [], z => z=e
  | j :: js, z => ∃ a, Premises P e f q js a ∧ Both P e f (q j) a z

def Fires (P : X → X → Prop) (e f : X) (q : Nat → X) (i : Nat) (r : Rule) (z : X) : Prop :=
  ∃ a, TestBit P e (r.2=i) a ∧ ∃ c, Premises P e f q r.1 c ∧ Both P e f a c z

def AnyRule (P : X → X → Prop) (e f : X) (q : Nat → X) (i : Nat) : Table → X → Prop
  | [], z => Origin P z
  | r :: rs, z => ∃ a, Fires P e f q i r a ∧
      ∃ c, AnyRule P e f q i rs c ∧ EitherBit P e f a c z

def Update (P : X → X → Prop) (e f : X) (T : Table) (xs : List Nat)
    (q : Nat → X) (i : Nat) (z : X) : Prop :=
  ∃ a, TestBit P e (i ∈ xs) a ∧ ∃ c, AnyRule P e f q i T c ∧ EitherBit P e f a c z

variable {P : X → X → Prop} (C : ChartMap P)

theorem testBit_iff (A : Prop) [Decidable A] (z : X) :
    TestBit P C.E A z ↔ z=C.bitPoint (decide A) := by
  by_cases h : A <;> simp [TestBit,h,C.origin] <;> rfl

theorem premises_iff (b : Nat → Bool) (js : List Nat) (z : X) :
    Premises P C.E C.F (fun j => C.bitPoint (b j)) js z ↔ z=C.bitPoint (js.all b) := by
  induction js generalizing z with
  | nil => rfl
  | cons j js ih =>
    simp only [Premises,ih,exists_eq_left,C.both,List.all_cons]

theorem fires_iff (b : Nat → Bool) (i : Nat) (r : Rule) (z : X) :
    Fires P C.E C.F (fun j => C.bitPoint (b j)) i r z ↔
      z=C.bitPoint (decide (r.2=i) && r.1.all b) := by
  simp only [Fires,testBit_iff C,premises_iff C,exists_eq_left,C.both]

theorem anyRule_iff (b : Nat → Bool) (i : Nat) (T : Table) (z : X) :
    AnyRule P C.E C.F (fun j => C.bitPoint (b j)) i T z ↔
      z=C.bitPoint (T.any (fun r => decide (r.2=i) && r.1.all b)) := by
  induction T generalizing z with
  | nil => exact C.origin z
  | cons r rs ih =>
    simp only [AnyRule,fires_iff C,ih,exists_eq_left,C.eitherBit,List.any_cons]

theorem update_iff (T : Table) (xs : List Nat) (b : Nat → Bool) (i : Nat) (z : X) :
    Update P C.E C.F T xs (fun j => C.bitPoint (b j)) i z ↔ z=C.bitPoint (update T xs b i) := by
  simp only [Update,testBit_iff C,anyRule_iff C,exists_eq_left,C.eitherBit,update]

end Concise.NativeGateUpdate
