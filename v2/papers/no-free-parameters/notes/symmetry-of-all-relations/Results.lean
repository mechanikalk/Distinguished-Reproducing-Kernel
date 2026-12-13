import Group
import Selection
import Four
import NoBox
import Rigidity
import FixedMarks

/-! Compare the proposed principle with the actual geometric targets. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest
open LocalBook (Pressure pressure_iff three_iff three_equation)
open RelationalSymmetry (pressure_iff_local_rigidity)
open Concise.NativeIncidencePlane (Radial Origin)

section Targets
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def First (Q : X → X → Prop) (e f : X) := Fork Q → LeanPencils Q e f
def Second (Q : X → X → Prop) (e f i : X) :=
  LeanPencils Q e f → ¬ Box Q ∧ PointTests Q e f i
def Third (Q : X → X → Prop) (e f i : X) :=
  ¬ Box Q → PencilMoves Q e f ∧ Reflection Q e f i ∧ Projection Q e f

/-- Check that the targets did not drift from the imported definition. -/
theorem target :
    Pressure Q e f i ↔ First Q e f ∧ Second Q e f i ∧ Third Q e f i := Iff.rfl

/-- The symmetry interpretation in the two main examples. In addition to
the group equality we ask for all tuple orbits, a unique move read from
each row, a symmetric table, exact unweighted reproduction, and a reversible event. -/
def Realized (Q : X → X → Prop) :=
  ∃ (L : Law X) (K : Kernel X) (j : X → X) (sites : List X),
    FullDatum L K Q j ∧ CompleteTuples L K ∧ Reproduces sites K ∧
    (∀ x y, K x y < 0 ↔ y = j x) ∧ (∀ x y, K x y = K y x) ∧
    (∀ s, FullDatum.event K j (j s) = (K,s) ∧ FullDatum.event K j s = (K,j s))

theorem six_realized : Realized Six.Q :=
  ⟨_,_,_,_,Six.datum,Six.complete_tuples,Six.unweighted,Six.generated,Six.symmetric,Six.datum.history⟩

theorem four_realized : Realized Four.Q := by
  refine ⟨_,_,_,_,Four.datum,Four.complete_tuples,Four.reproduce,Four.generated,?_,Four.datum.history⟩
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

local instance : Zero (Kernel Six.Pt) := ⟨fun _ _ => 0⟩

/-- One admitted presentation witnesses both readings of symmetry at once.
The group output and the numerical return are calculated on its successor.
The incidence read from the group is the zero set of the reproducing table. -/
theorem simultaneous :
    ∃ s : Six.State, Six.admitted s ∧ Six.admitted (Six.advance s) ∧ Six.advance s ≠ s ∧
      Six.groupEvent s = (Six.symmetry s,Six.advance s) ∧
      Six.groupEvent (Six.advance s) = (Six.symmetry s,s) ∧
      Six.action s = (Six.K,Six.advance s) ∧ Six.action (Six.advance s) = (Six.K,s) ∧
      Reproduces Six.sites Six.K ∧
      CompleteTuples Six.law Six.K ∧ Six.domain.ReproductiveBranch ∧
      (∀ x y, triangle (Six.symmetry s) x y ↔ Six.K x y = 0) ∧
      Fork Six.Q ∧ ¬ Box Six.Q ∧ ∀ a b c, ¬ Pressure Six.Q a b c := by
  obtain ⟨_,_,ha,ne,g,g',_⟩ := Six.group_obstruction Six.start
  refine ⟨id,Six.start,ha,ne,g,g',Six.exact_return Six.start,?_,Six.unweighted,
    Six.complete_tuples,Six.branch,?_,Six.fork,Six.no_box,Six.no_pressure⟩
  · rw [Six.exact_return ha,Six.back Six.start]
  · rw [Six.incidence_from_group Six.start]
    exact Six.reads

/-- Each attempted universal implication has a witness with distinct marks.
The first and third fail together on six sites. The second fails on four. -/
theorem failures :
    (∃ (Y : Type) (R : Y → Y → Prop), Realized R ∧ Fork R ∧ ¬ Box R ∧
      (∃ a b c : Y, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      (∀ a b, ¬ First R a b) ∧ ∀ a b c, ¬ Third R a b c) ∧
    (∃ (Y : Type) (R : Y → Y → Prop) (a b c : Y), Realized R ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ First R a b ∧ ¬ Second R a b c ∧ Third R a b c) := by
  open Six.Col in
    exact ⟨⟨_,_,six_realized,Six.fork,Six.no_box,
      ⟨(false,a),(false,b),(false,c),by decide,by decide,by decide⟩,
      Six.fails_first,Six.fails_third⟩,
      ⟨_,_,Four.e,Four.f,Four.i,four_realized,Four.marks.1,Four.marks.2.1,Four.marks.2.2,
        (Four.other_two Four.i).1,Four.fails_second _,(Four.other_two _).2⟩⟩

/-- Even choosing the marks *after* seeing the kernel cannot help. -/
theorem not_derivable :
    ¬ (∀ (Y : Type) (R : Y → Y → Prop), Realized R → ∃ a b c, Pressure R a b c) := by
  intro h
  obtain ⟨a,b,c,p⟩ := h _ _ six_realized
  exact Six.no_pressure a b c p

theorem recovery_iff : LocalBook.Equation (LocalBook.meaning Q e f i) ↔ Pressure Q e f i :=
  three_equation.symm.trans pressure_iff.symm

theorem fails_recovery (a b c : Six.Pt) :
    ¬ LocalBook.Equation (LocalBook.meaning Six.Q a b c) :=
  fun eq => Six.no_pressure a b c (recovery_iff.mp eq)

/-- Concrete failure of the forward reproduction of true claims. Record
15 is true. Its only designated instruction requires record 1, which is false. -/
theorem lost_fork (a b c : Six.Pt) :
    let V := LocalBook.meaning Six.Q a b c
    V 15 ∧ ¬ ∃ r ∈ LocalBook.rules, r.2 = 15 ∧ Concise.NativeClosureProof.Holds V r.1 := by
  refine ⟨Six.fork,?_⟩
  rintro ⟨r,mem,head,holds⟩
  have required : 1 ∈ r.1 := by
    unfold LocalBook.rules at mem
    repeat' (cases mem <;> first | decide | cases head | rename_i mem)
  exact Six.no_grid a b (holds 1 required)

/-- The small geometric consequence a derivation would already have to
supply. At any nonempty column e, some edge to e lies in no triangle
when incidence is symmetric and irreflexive. Only cover is needed. -/
theorem radial_witness (grid : LeanPencils Q e f) (loopless : ∀ x, ¬ Q x x)
    (hit : ∃ x, Q x e) : ∃ u, Q u e ∧ ¬ ∃ z, Q e z ∧ Q u z := by
  obtain ⟨x,hx⟩ := hit
  obtain ⟨u,_,g⟩ := grid.cover x
  have hu : Q u e := (g.2.2.1 _ (.inl rfl)).mpr hx
  refine ⟨u,hu,?_⟩
  exact g.1.elim (fun eq => False.elim (loopless u (eq ▸ hu))) id

end Targets

namespace Path
def law (u : Pt → Pt) := ∀ x y, Q x y ↔ Q (u x) (u y)
theorem datum : FullDatum law K Q turn := by
  refine ⟨⟨e,e,nonzero⟩,fun _ _ => Iff.rfl,?_,turn_twice,⟨e,moves⟩,turn_preserves,?_⟩
  · intro g p
    refine ⟨fun h => lift ⟨g,p.inj,p.onto,h⟩,?_⟩
    intro h x y
    exact iff_of_eq (congrArg (fun z => z=0) (h x y).symm)
  · exact fun g p h x => (turn_commutes ⟨g,p.inj,p.onto,h⟩ x).symm

/-- Even observing an origin and trivial marked stabilizer does not
supply the missing local constructions. -/
theorem rigid_failure :
    FullDatum law K Q turn ∧ (∀ x, Origin Q x ↔ x=o) ∧
      (∀ x y, (∀ z, Q x z ↔ Q y z) → x=y) ∧ Fork Q ∧ ¬ Box Q ∧
      MarkedRigidity Q e f i ∧ ¬ LocalData Q e f i ∧ ¬ Pressure Q e f i := by
  have rigid : MarkedRigidity Q e f i := fun g a b _ => funext (fixes_two g a b)
  exact ⟨datum,origin_iff,separated,fork,no_box,rigid,
    fun localData => no_pressure e f i (pressure_iff_local_rigidity.mpr ⟨localData,rigid⟩),
    no_pressure e f i⟩
end Path

variable {X : Type} {Q : X → X → Prop} {e f i : X}

/-- In the presence of the local constructions and sparse limit tests,
working on the observed rows removes the duplicate-representative issue. -/
theorem on_observations (h : LocalData Q e f i) :
    Pressure (RowRelation Q) (row Q e) (row Q f) (row Q i) :=
  pressure_iff.mpr (three_iff.mpr (LocalBook.on_rows h))

#print axioms target
#print axioms six_realized
#print axioms four_realized
#print axioms simultaneous
#print axioms failures
#print axioms not_derivable
#print axioms recovery_iff
#print axioms fails_recovery
#print axioms lost_fork
#print axioms radial_witness
#print axioms Path.datum
#print axioms Path.rigid_failure
#print axioms on_observations
end Concise.NativeIncidenceDiagram.SymmetryTest
