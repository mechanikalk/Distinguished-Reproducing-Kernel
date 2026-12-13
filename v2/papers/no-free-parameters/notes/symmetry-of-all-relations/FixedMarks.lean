import AllRelations

/-!
Five points with three distinguished unary predicates. The only nonidentity
symmetry exchanges the two unnamed points. All three marks stay fixed.
-/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Fixed
open LocalBook (Pressure)

inductive Pt where
  | e | f | i | a | b
  deriving DecidableEq
open Pt

def law (u : Pt → Pt) := u e = e ∧ u f = f ∧ u i = i

/-- Arguments in the order e, f, i, a, b. -/
def row (v w x y z : Rat) (p : Pt) : Rat :=
  Pt.casesOn (motive := fun _ => Rat) p v w x y z

def K (p : Pt) : Pt → Rat :=
  Pt.casesOn (motive := fun _ => Pt → Rat) p
    (row (1/5) (2/5) 0  0     0)
    (row (2/5) (4/5) 0  0     0)
    (row 0     0     1  0     0)
    (row 0     0     0 (1/2) (-1/2))
    (row 0     0     0 (-1/2) (1/2))

abbrev Q (x y : Pt) := K x y = 0

def turn (p : Pt) : Pt := Pt.casesOn (motive := fun _ => Pt) p e f i b a

theorem marks (x : Pt) :
    (K x x = 1/5 ↔ x = e) ∧ (K x x = 4/5 ↔ x = f) ∧ (K x x = 1 ↔ x = i) := by
  cases x <;> decide +kernel

theorem generated (x y : Pt) :
    K x y = (if K x x = 1/2 then -1/2 else K x x) ↔ y = turn x := by
  cases x <;> cases y <;> decide +kernel

theorem twice (x : Pt) : turn (turn x) = x := by cases x <;> rfl

theorem turn_fixed : law turn := ⟨rfl,rfl,rfl⟩

theorem returns (x y : Pt) : K (turn x) (turn y) = K x y := by
  cases x <;> cases y <;> rfl

/-- There are exactly two possible actions on all five points. -/
theorem actions (u : Pt → Pt) (p : Perm u) (h : law u) :
    (∀ x, u x = x) ∨ (∀ x, u x = turn x) := by
  have last (x : Pt) (he : x ≠ e) (hf : x ≠ f) (hi : x ≠ i) : u x = a ∨ u x = b := by
    cases k : u x with
    | e => exact False.elim (he (p.inj (k.trans h.1.symm)))
    | f => exact False.elim (hf (p.inj (k.trans h.2.1.symm)))
    | i => exact False.elim (hi (p.inj (k.trans h.2.2.symm)))
    | a => exact .inl rfl
    | b => exact .inr rfl
  have ne : u a ≠ u b := fun eq => (show a ≠ b by decide +kernel) (p.inj eq)
  rcases last a (by decide +kernel) (by decide +kernel) (by decide +kernel) with ga|ga <;>
    rcases last b (by decide +kernel) (by decide +kernel) (by decide +kernel) with gb|gb
  · exact False.elim (ne (ga.trans gb.symm))
  · left
    intro x
    cases x <;> first | exact h.1 | exact h.2.1 | exact h.2.2 | exact ga | exact gb
  · right
    intro x
    cases x <;> first | exact h.1 | exact h.2.1 | exact h.2.2 | exact ga | exact gb
  · exact False.elim (ne (ga.trans gb.symm))

theorem exact_law (u : Pt → Pt) (p : Perm u) : law u ↔ Preserves K u := by
  constructor
  · intro h x y
    rcases actions u p h with d|j
    · rw [d x,d y]
    · rw [j x,j y,returns]
  · intro s
    exact ⟨(marks _).1.mp (s e e),(marks _).2.1.mp (s f f),(marks _).2.2.mp (s i i)⟩

theorem datum : FullDatum law K Q turn := by
  refine ⟨⟨e,e,by decide +kernel⟩,fun _ _ => Iff.rfl,exact_law,twice,⟨a,by decide +kernel⟩,returns,?_⟩
  intro u p h x
  rcases actions u p h with d|j
  · rw [d x,d (turn x)]
  · rw [j x,j (turn x)]

theorem complete {g : Pt → Pt} (p : Perm g) : AllRelations law g ↔ Preserves K g :=
  datum.complete p

def sites : List Pt := [e,f,i,a,b]

theorem reproduce : Reproduces sites K := by
  refine ⟨by decide +kernel,?_,?_⟩
  · intro x
    cases x <;> decide +kernel
  · funext x y
    cases x <;> cases y <;> decide +kernel

theorem gram (x y : Pt) : (sites.map (fun z => K x z * K y z)).sum = K x y := by
  cases x <;> cases y <;> decide +kernel

theorem box : Box Q := ⟨e,f,a,b,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem no_pressure (s t m : Pt) : ¬ Pressure Q s t m := fun h => h.no_box box

/-- A changed coordinate must have exchanged a and b. Its row and the
diagonal together determine the action at every other coordinate. -/
theorem force_turn (x y : Pt) (diag : K x x = K y y) (ne : x ≠ y) :
    ∀ u v, K u u = K v v → K x u = K y v → turn u = v := by
  have pair : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    have cases' : ∀ z w, K z z = K w w → z ≠ w →
        (z = a ∧ w = b) ∨ (z = b ∧ w = a) := by
      intro z w
      cases z <;> cases w <;> decide +kernel
    exact cases' _ _ diag ne
  intro u v
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases u <;> cases v <;> decide +kernel

theorem tuples : CompleteTuples law K := by
  intro I x y
  constructor
  · intro h
    exact Classical.byCases (p := ∃ j, x j ≠ y j)
      (fun ⟨j,d⟩ => ⟨turn,perm_of_twice twice,turn_fixed,
        fun k => force_turn _ _ (h j j) d _ _ (h k k) (h j k)⟩)
      (fun same => ⟨id,perm_of_twice (fun _ => rfl),⟨rfl,rfl,rfl⟩,
        fun k => Decidable.byCases (p := x k = y k) (fun eq => eq)
          (fun ne => False.elim (same ⟨k,ne⟩))⟩)
  · rintro ⟨u,p,l,agree⟩ j k
    rw [← agree j,← agree k,(exact_law u p).mp l]

#print axioms force_turn
#print axioms tuples

#print axioms marks
#print axioms generated
#print axioms twice
#print axioms turn_fixed
#print axioms returns
#print axioms actions
#print axioms exact_law
#print axioms datum
#print axioms complete
#print axioms reproduce
#print axioms gram
#print axioms box
#print axioms no_pressure
end Concise.NativeIncidenceDiagram.SymmetryTest.Fixed
