import NativeGenerationFrame
import NativeGenerationShiftCore

/-! Establish axis tests before any dilation is available. The shifts
alone furnish the separation and the decision on an axial difference
used in lifting a sweep from one column to all points. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same Grid)
open PencilMoves (zero_axis)
variable {X : Type} {Q M : X → X → Prop} {T : X → X → X → Prop}
variable {e f i o a b x y z u v k : X}

structure ShiftFrame (Q : X → X → Prop) (e f : X) : Prop extends Frame Q e f where
  shifts : ∃ T, Reversible Q T

namespace ShiftFrame
variable (h : ShiftFrame Q e f)
include h

theorem separate : Separates Q e f := by
  intro x y hx hy
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,s⟩ := h.shifts
  obtain ⟨d,u⟩ := s.onto x y
  have hd : Origin Q d := by
    apply h.detect
    intro t ht g
    rcases ht with r|r
    · exact ho _ ((s.back h.unit (s.zero ho x).2 u hx t r).mpr g)
    · exact ho _ ((s.back h.upright (s.zero ho x).2 u hy t r).mpr g)
  intro k
  have step (n : ¬ Origin Q k) : Q x k ↔ Q y k :=
    s.compatible n ident (fun t _ => ⟨fun g => (ho t g).elim,fun g => (hd t g).elim⟩)
      (s.zero ho x).2 u k (.inl rfl)
  exact ⟨fun g => (step fun a => h.right_zero a _ g).mp g,
    fun g => (step fun a => h.right_zero a _ g).mpr g⟩

theorem first_line (ho : Origin Q o) (low : Same Q f o x) : Radial Q e x := by
  obtain ⟨_,_,g⟩ := h.cover x
  have eq := h.axis g.1 (h.separate (flip g.2.2.1) (link (flip low) (h.low ho g.1)))
  exact eq.symm ▸ g.1

theorem axis_unique (rx : Radial Q e x) (ry : Radial Q e y) (s : Same Q e x y) :
    x=y := by
  obtain ⟨_,ho⟩ := h.origin
  exact h.axis ry (h.separate s (link (flip (h.low ho rx)) (h.low ho ry)))

theorem at_unit (rx : Radial Q e x) (ry : Radial Q e y) :
    ∃ z, Radial Q e z ∧ ∀ k, ¬ Origin Q k → (Same Q k x y ↔ Same Q k e z) := by
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,s⟩ := h.shifts
  obtain ⟨d,xy⟩ := s.onto x y
  obtain ⟨z,ez⟩ := s.total e d
  have same (k : X) (nk : ¬ Origin Q k) : Same Q k x y ↔ Same Q k e z :=
    ⟨fun g => s.compatible nk ident (s.back nk (s.zero ho x).2 xy g) (s.zero ho e).2 ez,
     fun g => s.compatible nk ident (s.back nk (s.zero ho e).2 ez g) (s.zero ho x).2 xy⟩
  have low := (same f h.upright).mp (link (flip (h.low ho rx)) (h.low ho ry))
  exact ⟨z,h.first_line ho (link (h.low ho (.inl rfl)) low),same⟩

theorem decide_axis (rx : Radial Q e x) (ry : Radial Q e y) : x=y ∨ x≠y := by
  obtain ⟨_,rz,compare⟩ := h.at_unit rx ry
  rcases id rz with eq|no
  · subst_vars
    exact .inl (h.axis_unique rx ry ((compare e h.unit).mpr ident))
  · right
    rintro rfl
    have eq := h.axis_unique (.inl rfl) rz ((compare e h.unit).mp ident)
    exact h.unit fun _ hit => no ⟨_,hit,eq ▸ hit⟩

theorem zero_or (rx : Radial Q e x) : Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨_,ho⟩ := h.origin
  rcases h.decide_axis rx (zero_axis ho) with eq|ne
  · exact .inl (eq.symm ▸ ho)
  · exact .inr fun u => ne (h.axis (zero_axis ho)
      (fun t => ⟨fun j => (u t j).elim,fun j => (ho t j).elim⟩))

theorem stays (rx : Radial Q e x) (nx : ¬ Origin Q x) (r : Radial Q x y) :
    Radial Q e y := by
  obtain ⟨_,d,s,_⟩ := h.swap
  obtain ⟨o,ho⟩ := h.origin
  obtain ⟨_,so⟩ := d.left o
  obtain ⟨_,sx⟩ := d.right x
  obtain ⟨_,sy,_,ry⟩ := d.flip.ray sx r
  have hu := (d.origin so).mp ho
  have low := d.flip.same s so sx (h.low hu rx)
  have along := h.along ho (fun hz => nx ((d.origin sx).mp hz)) low ry
  exact h.first_line hu (d.same s so sy along)

theorem reaches (sw : Sweep Q e) : Direction.Transitive Q e := by
  intro x
  obtain ⟨a,_,g⟩ := h.cover x
  rcases h.zero_or g.1 with ho|ne
  · obtain ⟨_,d,s,_⟩ := h.swap
    obtain ⟨_,so⟩ := d.left a
    obtain ⟨_,sx⟩ := d.left x
    exact ⟨_,_,d,sx,h.first_line ((d.origin so).mp ho) (d.same s so sx g.2.2.1)⟩
  · obtain ⟨y,_,gy,r,_⟩ := h.projection _ _ _ _ g (fun h => ne h.1) (.inl rfl)
    have ny : ¬ Origin Q y := fun hz =>
      h.unit (h.axis (.inl rfl) (h.separate (flip gy.2.2.1) (h.low hz (.inl rfl))) ▸ hz)
    obtain ⟨_,_,d,sy,ry⟩ := sw y gy.2.2.1
    obtain ⟨_,sx,_,rx⟩ := d.ray sy r
    exact ⟨_,_,d,sx,h.stays ry (fun hz => ny ((d.origin sy).mpr hz)) rx⟩

theorem reciprocity (sw : Sweep Q e) (x y : X) (edge : Q x y) : Q y x := by
  obtain ⟨_,_,d,sx,r⟩ := h.reaches sw x
  obtain ⟨_,sy⟩ := d.left y
  exact (d.edge sy sx).mpr (h.reverse r ((d.edge sx sy).mp edge))

end ShiftFrame
#print axioms ShiftFrame.separate
#print axioms ShiftFrame.at_unit
#print axioms ShiftFrame.decide_axis
#print axioms ShiftFrame.reaches
#print axioms ShiftFrame.reciprocity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
