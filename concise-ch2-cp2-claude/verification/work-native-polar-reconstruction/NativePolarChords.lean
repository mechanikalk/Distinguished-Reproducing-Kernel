import NativeOutputSolution

/-! A column contains the affine line through any two of its points.
The line construction uses only addition and scaling on the marked grid. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (AddPoint ChartMap)
variable {X Y : Type}

def Chords (Q : X → X → Prop) (e f : X) :=
  ∀ y x z w u v a, Q x y → Q z y → AddPoint Q e f x w z →
    Scale Q e f a w u → AddPoint Q e f x u v → Q v y

theorem chart_chords {Q : X → X → Prop} (C : ChartMap Q) : Chords Q C.E C.F := by
  intro y x z w u v a hx hz hw hu hv
  obtain ⟨p,q,rfl⟩ := C.exists_xy x
  obtain ⟨c,d,rfl⟩ := C.exists_xy y
  obtain ⟨r,s,rfl⟩ := C.exists_xy w
  obtain ⟨t,rfl⟩ := (C.axis _).mp hu.1
  obtain rfl := (C.addPoint _ _ _ _ _).mp hw
  obtain rfl := (scale_iff C _ _ _ _).mp hu
  obtain rfl := (C.addPoint _ _ _ _ _).mp hv
  rw [C.incident] at hx hz ⊢
  grind only

theorem Relabel.chords {Q : X → X → Prop} {R : Y → Y → Prop} (l : Relabel Q R) (e f : X) :
    Chords Q e f ↔ Chords R (l.send e) (l.send f) := by
  constructor
  · intro h y x z w u v a hx hz hw hu hv
    obtain ⟨y,rfl⟩ := l.onto y
    obtain ⟨x,rfl⟩ := l.onto x
    obtain ⟨z,rfl⟩ := l.onto z
    obtain ⟨w,rfl⟩ := l.onto w
    obtain ⟨u,rfl⟩ := l.onto u
    obtain ⟨v,rfl⟩ := l.onto v
    obtain ⟨a,rfl⟩ := l.onto a
    exact (l.respects _ _).mp (h y x z w u v a ((l.respects _ _).mpr hx)
      ((l.respects _ _).mpr hz) ((l.addition _ _ _ _ _).mpr hw)
      ((l.scale _ _ _ _ _).mpr hu) ((l.addition _ _ _ _ _).mpr hv))
  · intro h y x z w u v a hx hz hw hu hv
    exact (l.respects _ _).mpr (h _ _ _ _ _ _ _ ((l.respects _ _).mp hx)
      ((l.respects _ _).mp hz) ((l.addition _ _ _ _ _).mp hw)
      ((l.scale _ _ _ _ _).mp hu) ((l.addition _ _ _ _ _).mp hv))

#print axioms Chords
#print axioms Relabel.chords
#print axioms chart_chords
end Concise.NativeIncidenceDiagram
