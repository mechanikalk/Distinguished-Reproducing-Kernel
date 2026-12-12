import NativePointDynamics

/-! A register reads a numeral in its own frame. Moving both arguments
and values preserves the number and reflects any failed read. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Numeral)
variable {X Y I : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {sign : Bool}
  {s t : PointState X I} {k : X → X → X} {r : Relabel Q Q}

theorem Relabel.numeral (l : Relabel Q R) (e f : X) (n : Nat) (x : X) :
    Numeral Q e f n x ↔ Numeral R (l.send e) (l.send f) n (l.send x) := by
  induction n generalizing x with
  | zero => exact l.origin x
  | succ n ih =>
    rw [Numeral,Numeral]
    constructor
    · rintro ⟨y,h,g⟩
      exact ⟨_,(ih y).mp h,(l.plus _ _ _ _ _).mp g⟩
    · rintro ⟨y,h,g⟩
      obtain ⟨a,rfl⟩ := l.onto y
      exact ⟨a,(ih a).mpr h,(l.plus _ _ _ _ _).mpr g⟩

def Reads (Q : X → X → Prop) (s : PointState X I) (i : I) (n : Nat) :=
  ∀ x, Numeral Q s.e s.f n (s.cell i x)

theorem read_step (hr : Rotation Q s.e s.f r) (h : Step Q sign s k t) (i : I) (n : Nat) :
    Reads Q s i n ↔ Reads Q t i n := by
  have he := (hr.1.2 _ _).mp h.2.2.1
  have hf := (hr.1.2 _ _).mp h.2.2.2.1
  have eq (x : X) : Numeral Q s.e s.f n (s.cell i x) ↔
      Numeral Q t.e t.f n (t.cell i (r.send x)) := by
    have hx := (hr.1.2 _ _).mp (h.2.2.2.2 i x _ ((hr.1.2 x _).mpr rfl))
    rw [he,hf,hx]
    exact r.numeral _ _ _ _
  constructor
  · intro hs y
    obtain ⟨x,rfl⟩ := r.onto y
    exact (eq x).mp (hs x)
  · exact fun ht x => (eq x).mpr (ht _)

#print axioms Relabel.numeral
#print axioms read_step
end Concise.NativeIncidenceDiagram
