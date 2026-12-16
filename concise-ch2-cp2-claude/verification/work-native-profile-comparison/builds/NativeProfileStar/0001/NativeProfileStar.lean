import NativeProfileTransport

/-! Reflection fixes the two axes and reverses the imaginary mark.
Substitution in both terms lets the same questions test the reflected
point and its polar, even when the carriers differ. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Opposite Conjugate)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
  {e f i j x y : X} {a b c p q : Y}

private def reflected : GaussianTerm → GaussianTerm
  | .zero => .zero
  | .one => .one
  | .imag => .neg .imag
  | .neg t => .neg (reflected t)
  | .add t s => .add (reflected t) (reflected s)
  | .mul t s => .mul (reflected t) (reflected s)
  | .inv t => .inv (reflected t)

private theorem change_mark (h : Three Q e f i) (neg : Opposite Q e f i j)
    (t : GaussianTerm) (x : X) : t.Draw Q e f j x ↔ (reflected t).Draw Q e f i x := by
  induction t generalizing x with
  | zero | one => exact Iff.rfl
  | imag =>
    have d : GaussianTerm.Draw Q e f i (.neg .imag) j := ⟨i,rfl,neg⟩
    exact ⟨fun eq => (show x=j from eq).symm ▸ d,fun g => term_single h g d⟩
  | neg _ ih | inv _ ih => exact exists_congr fun u => and_congr (ih u) Iff.rfl
  | add _ _ ih jh | mul _ _ ih jh =>
    exact exists_congr fun u => and_congr (ih u)
      (exists_congr fun v => and_congr (jh v) Iff.rfl)

private theorem change_window (h : Three Q e f i) (neg : Opposite Q e f i j)
    (x : X) (t s : GaussianTerm) :
    Window Q e f j x t s ↔ Window Q e f i x (reflected t) (reflected s) := by
  apply exists_congr
  intro u
  apply and_congr (change_mark h neg t u)
  apply or_congr Iff.rfl
  iterate 5
    apply exists_congr
    intro
  iterate 4
    apply and_congr Iff.rfl
  exact change_mark h neg s _

private theorem change_polar (h : Three Q e f i) (neg : Opposite Q e f i j)
    (x : X) (t s : GaussianTerm) :
    PolarWindow Q e f j x t s ↔ PolarWindow Q e f i x (reflected t) (reflected s) :=
  exists_congr fun u => and_congr Iff.rfl (and_congr Iff.rfl (change_window h neg u t s))

private theorem reflect_tests (h : Three Q e f i) (cx : Conjugate Q e f x y) :
    ∃ j, Opposite Q e f i j ∧ SameTests Q e f i y Q e f j x := by
  obtain ⟨_,moves,mirror,project,_⟩ := h.ground
  have rev := moves.conj_involutive mirror project h.no_box cx
  have ho := mirror.origin
  obtain ⟨g,ge,gf,neg,test⟩ := mirror
  have eq := ((Reflection.graph moves.grid ho moves.make g ge test y x).mp rev).2
  exact ⟨_,neg,eq.symm ▸ (Marked.tests (g:=g) (e:=e) (f:=f) (i:=i) ⟨ge,gf,rfl⟩ y)⟩

theorem star_tests (h : Three Q e f i) (k : Three R a b c)
    (g : SameTests Q e f i x R a b c p) (cx : Conjugate Q e f x y)
    (cy : Conjugate R a b p q) : SameTests Q e f i y R a b c q := by
  obtain ⟨j,neg,L⟩ := reflect_tests h cx
  obtain ⟨d,opp,M⟩ := reflect_tests k cy
  refine L.trans (SameTests.trans ⟨g.1,?_,?_⟩ M.symm)
  · exact fun t s => (change_window h neg x t s).trans
      ((g.2.1 _ _).trans (change_window k opp p t s).symm)
  · exact fun t s => (change_polar h neg x t s).trans
      ((g.2.2 _ _).trans (change_polar k opp p t s).symm)

#print axioms star_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile
