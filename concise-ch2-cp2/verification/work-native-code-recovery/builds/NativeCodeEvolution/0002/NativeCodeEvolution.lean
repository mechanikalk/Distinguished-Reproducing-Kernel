import NativeCodeTable

/-! All sites move at once. There is an intrinsic table test for
the destination address of each site. The successor kernel is
recomputed from the resulting state. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
namespace Orbit
open Whole (Symmetry Complete Exact Invariant Reads)


def undo (x : Pt) := turn (turn (turn x))

theorem turn_symmetry : Symmetry K turn :=
  ⟨turn_preserves,fun {x y} eq =>
    (turn_four x).symm.trans ((congrArg undo eq).trans (turn_four y)),
    fun y => ⟨undo y,turn_four y⟩⟩

def step (s : State) : State where
  sites := fill (fun x => turn (pos s x))
  full := by
    obtain ⟨v,left,right⟩ := s.full
    refine ⟨fun x => v (undo x),?_,?_⟩
    · intro x
      rw [get_fill]
      exact (congrArg v (turn_four (pos s x))).trans (left x)
    · intro y
      rw [get_fill]
      exact (congrArg turn (right (undo y))).trans (turn_four y)

theorem moved (s : State) (x : Pt) : pos (step s) x=turn (pos s x) :=
  get_fill (fun x => turn (pos s x)) x

def direction (xx xy yy : Val) := xx=yy ∧ xy=rotate xx

def destination (d : Table) (x y : Pt) := Whole.Rule (read d) direction x y

theorem generates (s : State) (x y : Pt) :
    destination (extract s) x y ↔ pos (step s) x=pos s y := by
  unfold destination Whole.Rule direction
  rw [entry,entry,entry,moved]
  exact (turn_iff _ _).trans eq_comm

theorem generated_iff (s t : State) :
    (∀ x y, destination (extract s) x y ↔ pos t x=pos s y) ↔ t=step s := by
  constructor
  · intro law
    apply State.equal
    intro x
    obtain ⟨y,eq⟩ := occurs s (pos (step s) x)
    exact ((law x y).mp ((generates s x y).mpr eq.symm)).trans eq
  · rintro rfl
    exact generates s

theorem natural_turn (g : Pt → Pt) (hg : Symmetry K g) (x : Pt) :
    turn (g x)=g (turn x) :=
  Whole.rule_exact (K:=K) (r:=direction) (step:=turn) turn_iff g hg x

theorem exact_return : Exact extract step :=
  fun s => ((complete s (step s)).mpr ⟨turn,turn_symmetry,fun x => (moved s x).symm⟩).symm

theorem returned (s : State) :
    Whole.action extract step s=(extract s,step s) := Whole.returns exact_return s

theorem four (s : State) : step (step (step (step s)))=s := by
  apply State.equal
  intro x
  rw [moved,moved,moved,moved,turn_four]

theorem distinct (s : State) : step (step s)≠s := by
  obtain ⟨x,hx⟩ := occurs s (.A .p0)
  intro eq
  have atSite := congrArg (fun t => pos t x) eq
  change pos (step (step s)) x=pos s x at atSite
  rw [moved,moved,hx] at atSite
  exact turn_square_ne atSite

theorem changing (s : State) : step s≠s :=
  fun eq => distinct s ((congrArg step eq).trans eq)

theorem predecessor (s : State) : ∃ t, extract t=extract s ∧ step t=s :=
  ⟨step (step (step s)),(exact_return _).trans ((exact_return _).trans (exact_return s)),four s⟩

/-- The whole fiber of the extraction is precisely one four-step orbit. -/
theorem fiber (s t : State) :
    extract s=extract t ↔ t=s ∨ t=step s ∨ t=step (step s) ∨ t=step (step (step s)) := by
  constructor
  · intro eq
    obtain ⟨g,h,act⟩ := (complete s t).mp eq
    rcases classify g h.preserves with a|a|a|a
    · exact .inl (State.equal fun x => (act x).symm.trans (a _))
    · exact .inr (.inl (State.equal fun x => (act x).symm.trans ((a _).trans (moved s x).symm)))
    · refine .inr (.inr (.inl (State.equal ?_)))
      intro x
      rw [moved,moved,← act,a]
    · refine .inr (.inr (.inr (State.equal ?_)))
      intro x
      rw [moved,moved,moved,← act,a]
  · rintro (rfl|rfl|rfl|rfl)
    · rfl
    · exact (exact_return _).symm
    · exact ((exact_return _).trans (exact_return _)).symm
    · exact ((exact_return _).trans ((exact_return _).trans (exact_return s))).symm

theorem different_tables : ∃ s t, extract s≠extract t := by
  let flip : Pt → Pt := fun x => match x with
    | .origin => .origin
    | .A r => .B r
    | .B r => .A r
  have twice (x : Pt) : flip (flip x)=x := by cases x <;> rfl
  refine ⟨start,present flip flip ⟨twice,twice⟩,fun eq => ?_⟩
  have bad := (table_equal _ _).mp eq (.A .p0) (.A .p0)
  exact Val.noConfusion (show Val.one .p0=Val.two .p0 from bad)

#print axioms generated_iff
#print axioms returned
#print axioms changing
#print axioms fiber
#print axioms different_tables
end Orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile
