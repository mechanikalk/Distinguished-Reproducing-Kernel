import NativePointDynamics
import NativeRealizedRotation
import NativeVolumeTransport

/-! On a relabeled plane, every state with a frame has one forward
orbit. The sign selects the readout at each step, while both signs give
the same next state. All comparisons of cells are pointwise. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
variable {X I : Type} {Q : X → X → Prop}

def Ready (Q : X → X → Prop) (s : PointState X I) := Frame Q s.e s.f

variable (l : Relabel (@orthogonal 2) Q) (s : PointState X I) (h : Ready Q s)

def orbitMotion : Relabel Q Q := Classical.choose (rotation_of_frame l h)

def orbit (t : Nat) : PointState X I :=
  Nat.rec s (fun _ p => advance (orbitMotion l s h) p) t

theorem orbit_zero : orbit l s h 0=s := rfl

theorem orbit_next (t : Nat) :
    orbit l s h (t+1)=advance (orbitMotion l s h) (orbit l s h t) := rfl

theorem orbit_rotation (t : Nat) :
    Rotation Q (orbit l s h t).e (orbit l s h t).f (orbitMotion l s h) := by
  induction t with
  | zero => exact Classical.choose_spec (rotation_of_frame l h)
  | succ t ih => exact advance_rotation ih

theorem orbit_ready (t : Nat) : Ready Q (orbit l s h t) :=
  (orbit_rotation l s h t).1.1

theorem orbit_step (t : Nat) (sign : Bool) :
    ∃ k, Step Q sign (orbit l s h t) k (orbit l s h (t+1)) ∧
      Readout Q (orbit l s h t).e (orbit l s h t).f sign k := by
  obtain ⟨k,hk⟩ := readout_of_frame l (orbit_ready l s h t) sign
  exact ⟨k,generated (orbit_rotation l s h t) hk,hk⟩

theorem orbit_four (t : Nat) : SameState (orbit l s h (t+4)) (orbit l s h t) :=
  fourth (orbit_rotation l s h t)

theorem orbit_short (t : Nat) :
    ¬ SameState (orbit l s h (t+1)) (orbit l s h t) ∧
    ¬ SameState (orbit l s h (t+2)) (orbit l s h t) ∧
    ¬ SameState (orbit l s h (t+3)) (orbit l s h t) :=
  nontrivial (orbit_rotation l s h t)

/-- A step from a pointwise equal copy of an orbit state determines
both the entire readout and all cells of the successor. -/
theorem step_at_orbit (t : Nat) (p : PointState X I) (hp : SameState p (orbit l s h t))
    (sign : Bool) (j : X → X → X) (u : PointState X I) :
    Step Q sign p j u ↔ Readout Q (orbit l s h t).e (orbit l s h t).f sign j ∧
      SameState u (orbit l s h (t+1)) := by
  have hr : Rotation Q p.e p.f (orbitMotion l s h) := by
    rw [hp.1,hp.2.1]
    exact orbit_rotation l s h t
  obtain ⟨k,hk⟩ := readout_of_frame l hr.1.1 sign
  have read : (∀ x y, j x y=k x y) ↔ Readout Q p.e p.f sign j := by
    constructor
    · intro he
      exact ⟨fun x y z => by rw [he]; exact hk.1 x y z,
        fun hs x y => by rw [he]; exact hk.2 hs x y⟩
    · exact fun hj x y => (hk.1 x y _).mp ((hj.1 x y _).mpr rfl)
  rw [determine hr hk,read,orbit_next]
  simp only [SameState,advance,hp.1,hp.2.1,hp.2.2]

theorem history_unique (p : Nat → PointState X I) (start : SameState (p 0) s)
    (next : ∀ t, ∃ sign k, Step Q sign (p t) k (p (t+1))) (t : Nat) :
    SameState (p t) (orbit l s h t) := by
  induction t with
  | zero => exact start
  | succ t ih =>
    obtain ⟨sign,k,hs⟩ := next t
    exact ((step_at_orbit l s h t _ ih sign k _).mp hs).2

/-- The labeling witness used to realize a rotation has no effect
on the pointwise orbit. -/
theorem orbit_independent (m : Relabel (@orthogonal 2) Q) (t : Nat) :
    SameState (orbit m s h t) (orbit l s h t) := by
  apply history_unique l s h (orbit m s h) ⟨rfl,rfl,fun _ _ => rfl⟩
  intro i
  obtain ⟨k,hs,_⟩ := orbit_step m s h i true
  exact ⟨true,k,hs⟩

theorem history_exists (sign : Nat → Bool) :
    ∃ k : Nat → X → X → X, ∀ t,
      Step Q (sign t) (orbit l s h t) (k t) (orbit l s h (t+1)) ∧
      Readout Q (orbit l s h t).e (orbit l s h t).f (sign t) (k t) :=
  ⟨fun t => Classical.choose (orbit_step l s h t (sign t)),
    fun t => Classical.choose_spec (orbit_step l s h t (sign t))⟩

theorem history_readout (p : Nat → PointState X I) (start : SameState (p 0) s)
    (sign : Nat → Bool) (k : Nat → X → X → X)
    (next : ∀ t, Step Q (sign t) (p t) (k t) (p (t+1))) (t : Nat) :
    Readout Q (orbit l s h t).e (orbit l s h t).f (sign t) (k t) := by
  have hp := history_unique l s h p start (fun i => ⟨_,_,next i⟩) t
  exact ((step_at_orbit l s h t _ hp _ _ _).mp (next t)).1

#print axioms orbit_step
#print axioms orbit_four
#print axioms orbit_short
#print axioms history_unique
#print axioms history_readout
end Concise.NativeIncidenceDiagram
