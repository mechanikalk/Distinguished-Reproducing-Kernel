import NativeLocalCloneMoves

/-! Conjugation fixes the corner. Extend it by fixing the extra
representative, and compare both representatives against the same
nonempty row. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
noncomputable section
namespace Concise.NativeIncidenceDiagram.Clone
open NativeIncidencePlane (Origin Radial Same Corner Grid Plus Times Opposite Conjugate AddPoint ChartMap)
open NativeCompletedScalarAlgebra
open NativeCauchyScalars (imag)
variable {X : Type} {Q : X → X → Prop} (C : ChartMap Q)
local notation "π" => collapse C
local notation "R" => relation C
local notation "E" => some C.E
local notation "F" => some C.F
local notation "I" => some (C.axisPoint imag)
variable {a b c d x y z : Option X}

theorem test : (∃ z, Times R E F a b z ∧ Opposite R E F E z) ↔
    ∃ z, Times Q C.E C.F (π a) (π b) z ∧ Opposite Q C.E C.F C.E z := by
  constructor
  · rintro ⟨z,h,g⟩
    exact ⟨π z,(times C).mp h,(opposite C).mp g⟩
  · rintro ⟨z,h,g⟩
    exact ⟨some z,(times C).mpr h,(opposite C).mpr g⟩

theorem conjugate : Conjugate R E F a b ↔ Conjugate Q C.E C.F (π a) (π b) := by
  constructor
  · rintro ⟨ha,hb,h⟩
    exact ⟨(axis C).mp ha,(axis C).mp hb,fun w hw =>
      (h (some w) ((axis C).mpr hw)).trans (test C)⟩
  · rintro ⟨ha,hb,h⟩
    exact ⟨(axis C).mpr ha,(axis C).mpr hb,fun w hw =>
      (h (π w) ((axis C).mp hw)).trans (test C).symm⟩

theorem data : AxisData R E F (fun a => some (C.axisPoint a)) := by
  have g := chart_axisData C
  refine ⟨(origin C).mpr g.zero,rfl,?_,fun a b => (plus C).mpr (g.add a b),
    fun a b => (times C).mpr (g.mul a b),fun a => (conjugate C).mpr (g.star a)⟩
  intro x hx
  obtain ⟨a,h⟩ := g.spans _ ((axis C).mp hx)
  exact ⟨a,(congrArg some h).trans (axis_unique C ((axis C).mp hx)).symm⟩

def extend (r : Relabel Q Q) (h : r.send C.D=C.D) : Relabel R R where
  send := Option.map r.send
  inj := by
    intro a b eq
    cases a <;> cases b
    · rfl
    · cases eq
    · cases eq
    · exact congrArg some (r.inj (Option.some.inj eq))
  onto := by
    intro a
    cases a with
    | none => exact ⟨none,rfl⟩
    | some x =>
      obtain ⟨y,rfl⟩ := r.onto x
      exact ⟨some y,rfl⟩
  respects := by
    have eq (x : Option X) : π (Option.map r.send x)=r.send (π x) := by
      cases x
      · exact h.symm
      · rfl
    intro x y
    unfold relation
    rw [eq,eq]
    exact r.respects _ _

theorem reflection : Reflection R E F I := by
  obtain ⟨r,he,hf,hi,ht⟩ := chart_reflection C
  have hd : r.send C.D=C.D := by
    have h := (r.corner _ _ _).mp ((C.corner C.D).mpr rfl)
    rw [he,hf] at h
    exact (C.corner _).mp h
  refine ⟨extend C r hd,congrArg some he,congrArg some hf,(opposite C).mpr hi,?_⟩
  intro x w hx hw
  rw [axis_unique C ((axis C).mp hx)]
  exact (ht (π x) (π w) ((axis C).mp hx) ((axis C).mp hw)).trans (test C (a:=w) (b:=some (r.send (π x)))).symm

theorem corner_edge : Q C.D (C.xy (-1) 0) :=
  (C.incident 1 1 (-1) 0).mpr (by rw [star_zero,star_neg,star_one]; grind only)

theorem box : Box R := by
  obtain ⟨u,v,hne,hu,hv⟩ := chart_neighbors C C.D ⟨_,corner_edge C⟩
  exact ⟨none,some C.D,some u,some v,(by intro h; cases h),
    fun h => hne (Option.some.inj h),hu,hu,hv,hv⟩

theorem not_separated : ¬ RowSeparation R :=
  fun h => h none (some C.D) (by intro h; cases h) (fun _ => Iff.rfl)
    ⟨some (C.xy (-1) 0),corner_edge C⟩

#print axioms data
#print axioms reflection
#print axioms box
#print axioms not_separated
end Concise.NativeIncidenceDiagram.Clone
