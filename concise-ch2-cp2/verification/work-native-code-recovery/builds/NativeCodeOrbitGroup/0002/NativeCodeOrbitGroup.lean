import NativeCodeOrbit

/-! The diagonal determines the orbit and one marked row determines
the phase. Consequently a kernel-preserving endomap is determined
everywhere by a single image. No injectivity or surjectivity premise
is needed. The quarter turn itself is specified by two table tests. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit

theorem turn_preserves (x y : Pt) : K (turn x) (turn y) = K x y := by
  cases x <;> cases y <;> repeat' (first | rfl | rename_i t; cases t)

theorem turn_four (x : Pt) : turn (turn (turn (turn x))) = x := by
  cases x <;> repeat' (first | rfl | rename_i t; cases t)

theorem turn_square_ne : turn (turn (.A .p0)) ≠ .A .p0 := by decide

theorem turn_iff (x y : Pt) :
    (K x x = K y y ∧ K x y = rotate (K x x)) ↔ y = turn x := by
  cases x <;> cases y <;> repeat' (first | decide | rename_i t; cases t)

private theorem phase_unique (r s t : Phase) : relative r s = relative r t → s=t := by
  cases r <;> cases s <;> cases t <;> decide

private theorem one_inj {s t : Phase} (h : Val.one s = Val.one t) : s=t := by
  cases h
  rfl

theorem locate (r : Phase) (x y : Pt) (d : K x x = K y y)
    (key : K (.A r) x = K (.A r) y) : x=y := by
  cases x <;> cases y
  · rfl
  · cases d
  · cases d
  · cases d
  · exact congrArg Pt.A (phase_unique r _ _ (one_inj key))
  · cases d
  · cases d
  · cases d
  · exact congrArg Pt.B (phase_unique r _ _ (one_inj key))

def Preserves (g : Pt → Pt) := ∀ x y, K (g x) (g y) = K x y

theorem phase_image (g : Pt → Pt) (hg : Preserves g) :
    ∃ r, g (.A .p0) = .A r := by
  have d := hg (.A .p0) (.A .p0)
  cases e : g (.A .p0) with
  | origin => rw [e] at d; cases d
  | A r => exact ⟨r,rfl⟩
  | B r => rw [e] at d; cases d

theorem agree (g f : Pt → Pt) (hg : Preserves g) (hf : Preserves f)
    (eq : g (.A .p0) = f (.A .p0)) : ∀ x, g x = f x := by
  obtain ⟨r,e⟩ := phase_image g hg
  intro x
  have a := hg (.A .p0) x
  have b := hf (.A .p0) x
  rw [e] at a
  rw [eq.symm.trans e] at b
  exact locate r _ _ ((hg x x).trans (hf x x).symm) (a.trans b.symm)

theorem classify (g : Pt → Pt) (hg : ∀ x y, K (g x) (g y) = K x y) :
    (∀ x, g x=x) ∨ (∀ x, g x=turn x) ∨ (∀ x, g x=turn (turn x)) ∨
    (∀ x, g x=turn (turn (turn x))) := by
  have square : Preserves (fun x => turn (turn x)) :=
    fun x y => (turn_preserves _ _).trans (turn_preserves x y)
  have cube : Preserves (fun x => turn (turn (turn x))) :=
    fun x y => (turn_preserves _ _).trans (square x y)
  obtain ⟨r,e⟩ := phase_image g hg
  cases r with
  | p0 => exact .inl (agree g (fun x => x) hg (fun _ _ => rfl) e)
  | p1 => exact .inr (.inl (agree g turn hg turn_preserves e))
  | p2 => exact .inr (.inr (.inl (agree g _ hg square e)))
  | p3 => exact .inr (.inr (.inr (agree g _ hg cube e)))

theorem classify_iff (g : Pt → Pt) :
    Preserves g ↔ (∀ x, g x=x) ∨ (∀ x, g x=turn x) ∨ (∀ x, g x=turn (turn x)) ∨
      (∀ x, g x=turn (turn (turn x))) := by
  refine ⟨classify g,?_⟩
  rintro (h|h|h|h) x y <;> rw [h x,h y]
  · rfl
  · exact turn_preserves x y
  · exact (turn_preserves _ _).trans (turn_preserves x y)
  · exact (turn_preserves _ _).trans ((turn_preserves _ _).trans (turn_preserves x y))

#print axioms turn_preserves
#print axioms turn_four
#print axioms turn_square_ne
#print axioms turn_iff
#print axioms locate
#print axioms phase_image
#print axioms agree
#print axioms classify
#print axioms classify_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit
