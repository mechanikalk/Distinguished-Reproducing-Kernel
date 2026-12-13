import PairOrbits
import Drk.Papers.DistinguishedReproducingKernel.Closure

/-!
The state is a presentation of the six sites. It has no kernel field.
Reading the two relations gives the comparison matrix. Its unique negative
entry in each row selects the move. The first output is computed by summing
over the six sites of the new presentation. Both inputs and outputs are
actual arguments of the existing DRK admission and transition definitions.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Six
open Col
abbrev State := Pt → Pt
local instance : Zero (Kernel Pt) := ⟨fun _ _ => 0⟩

def read (s : State) (x y : Pt) := code (side (s x) (s y)) (column (s x) (s y))
def admitted (s : State) := Perm s ∧ law s

/-- Total lookup outside the admitted domain. On every admitted state
there is exactly one match, so the order and fallback play no role. -/
def seek (m : Kernel Pt) (x : Pt) :=
  if m x (false,a) < 0 then (false,a)
  else if m x (false,b) < 0 then (false,b)
  else if m x (false,c) < 0 then (false,c)
  else if m x (true,a) < 0 then (true,a)
  else if m x (true,b) < 0 then (true,b)
  else (true,c)

def advance (s : State) : State := fun x => s (seek (read s) x)
def action (s : State) : Kernel Pt × State :=
  let t := advance s
  (square sites (read t), t)

theorem read_eq {s : State} (h : admitted s) : read s = K :=
  funext fun x => funext fun y => (exact_law s).mp h.2 x y

theorem lookup : ∀ x, seek K x = turn x := by
  rintro ⟨s,i⟩
  cases s <;> cases i <;> decide +kernel

theorem intrinsic {s : State} (h : admitted s) (x y : Pt) :
    read s x y < 0 ↔ y = seek (read s) x := by
  rw [read_eq h,lookup]
  exact generated _ _

theorem movement {s : State} (h : admitted s) (x : Pt) :
    advance s x = turn (s x) := by
  unfold advance
  rw [read_eq h,lookup]
  exact (natural s h.2 x).symm

theorem changes {s : State} (h : admitted s) : advance s ≠ s := by
  intro eq
  exact free _ ((movement h (false,a)).symm.trans (congrFun eq _))

theorem closed {s : State} (h : admitted s) : admitted (advance s) := by
  have p := perm_of_twice turn_twice
  refine ⟨⟨fun {x y} eq => h.1.inj (p.inj ((movement h x).symm.trans
    (eq.trans (movement h y)))),?_⟩,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := p.onto y
    obtain ⟨u,rfl⟩ := h.1.onto z
    exact ⟨u,movement h u⟩
  · intro x y
    rw [movement h,movement h]
    exact ⟨(turn_law _ _).1.trans (h.2 _ _).1,(turn_law _ _).2.trans (h.2 _ _).2⟩

theorem back {s : State} (h : admitted s) : advance (advance s) = s := by
  funext x
  rw [movement (closed h),movement h,turn_twice]

theorem exact_return {s : State} (h : admitted s) : action s = (K,advance s) := by
  change (square sites (read (advance s)),advance s) = _
  rw [read_eq (closed h),reproduce]

/-- All the invariant relationships hold in exactly the same places
after the state changes. This includes tuples containing the marks. -/
theorem transported {s : State} (h : admitted s) {I : Type}
    (R : (I → Pt) → Prop) (inv : Invariant law R) (t : I → Pt) :
    R (fun i => s (t i)) ↔ R (fun i => advance s (t i)) :=
  (inv s h.1 h.2 t).symm.trans (inv (advance s) (closed h).1 (closed h).2 t)

/-- For the older interface, proper carriage is implemented as exact
readout plus another distinct state with the same readout. The symmetry
results above are independent of that interface and its terminology. -/
def proposal : Drk.DRK.ClosureProposal (Kernel Pt) State where
  kernel := K
  kernel_ne_zero := by
    intro eq
    exact (by decide +kernel : K (false,a) (false,a) ≠ 0) (congrFun (congrFun eq (false,a)) (false,a))
  properlyCarries k s := read s = k ∧ ∃ t, t ≠ s ∧ read t = k
  action s := some (action s)

theorem start : admitted id := ⟨perm_of_twice (fun _ => rfl),fun _ _ => ⟨rfl,rfl⟩⟩

def domain : proposal.AdmittedDomain where
  admitted := admitted
  wellDefined := fun _ => ⟨_,rfl⟩
  carries := fun h => ⟨read_eq h,_,changes h,read_eq (closed h)⟩
  prior := by
    intro s h
    exact ⟨advance s,closed h,congrArg some ((exact_return (closed h)).trans
      (congrArg (fun t => (K,t)) (back h)))⟩

theorem transition {s : State} (h : admitted s) : domain.Transition s (advance s) :=
  ⟨h,congrArg some (exact_return h),closed h⟩

theorem branch : domain.ReproductiveBranch :=
  ⟨⟨id,start⟩,fun h => ⟨_,transition h⟩⟩

theorem obstruction :
    domain.ReproductiveBranch ∧ (∀ s, admitted s → advance s ≠ s) ∧
    FullDatum law K Q turn ∧ PairComplete law K ∧
    Fork Q ∧ ¬ Box Q ∧ ∀ e f i, ¬ LocalBook.Pressure Q e f i :=
  ⟨branch,fun _ h => changes h,datum,pair_complete,fork,no_box,no_pressure⟩

#print axioms read_eq
#print axioms intrinsic
#print axioms movement
#print axioms changes
#print axioms closed
#print axioms back
#print axioms exact_return
#print axioms transported
#print axioms transition
#print axioms branch
#print axioms obstruction
end Concise.NativeIncidenceDiagram.SymmetryTest.Six
