import DomainHistory
import DomainScale
import Pointwise
import ProfileRealization

/-! Compare generation from the whole table as one element with generation
from its sections. Gather the stronger internally typed counterexamples. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest
namespace Joint
variable {X : Type} {xs : List X} {w : Mass X} {H A : Kernel X}

/-- Start at H alone. No access to particular sites or individual sections. -/
inductive Alone (C : Rule X) (H : Kernel X) : Kernel X → Prop where
  | start : Alone C H H
  | add {A B} : Alone C H A → Alone C H B → Alone C H (fun x y => A x y + B x y)
  | scale (r : Rat) {A} : Alone C H A → Alone C H (times r A)
  | join {A B} : Alone C H A → Alone C H B → Alone C H (C A B)

private theorem scalar_product (xs : List X) (w : Mass X) (P Q : Kernel X)
    (a b : Rat) :
    product xs w (times a P) (times b Q) = times (a*b) (product xs w P Q) := by
  funext x y
  unfold product times
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind only

theorem alone_iff (fix : product xs w H H = H) :
    Alone (product xs w) H A ↔ ∃ c, A = times c H := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨1,by funext x y; exact (Rat.one_mul _).symm⟩
    | add _ _ ih jh =>
      obtain ⟨a,rfl⟩ := ih
      obtain ⟨b,rfl⟩ := jh
      exact ⟨a+b,by funext x y; unfold times; grind only⟩
    | scale r _ ih =>
      obtain ⟨a,rfl⟩ := ih
      exact ⟨r*a,by funext x y; unfold times; grind only⟩
    | join _ _ ih jh =>
      obtain ⟨a,rfl⟩ := ih
      obtain ⟨b,rfl⟩ := jh
      exact ⟨a*b,by rw [scalar_product,fix]⟩
  · rintro ⟨c,rfl⟩
    exact .scale c .start

/-- If a zero comparison exists, a strictly positive mass profile can
never come from composing the whole table alone. -/
theorem alone_misses_mass (fix : product xs w H H = H)
    (pos : ∀ x, 0 < w x) (hit : ∃ x y, H x y = 0) :
    ¬ Alone (product xs w) H (profile w) := by
  intro h
  obtain ⟨c,eq⟩ := (alone_iff fix).mp h
  obtain ⟨x,y,hxy⟩ := hit
  have hy := congrFun (congrFun eq x) y
  simp [times,profile,hxy] at hy
  have p := pos y
  grind only

/-- Stronger test in which every call in the update must have arguments
in the generated domain, the mass must itself be a generated profile,
and the actual Boolean incidence table must also be generated. -/
def InternalTest (Q : X → X → Prop) :=
  ∃ (L : Law X) (j : X → X) (ys : List X) (D : Data X),
    JointTest L Q j ys D ∧ DomainReturn D.rule D.k (Generated D.k) ∧
    Generated D.k (BoolTest.indicator D.k) ∧
    ∃ p : Internal D.k, p.k.val = D.k ∧ p.mass.val = profile D.mass ∧
      (∀ A B, (p.rule A B).val = D.rule A.val B.val) ∧
      internalStep p = p ∧ newDomain p = Generated D.k ∧
      (∀ A, ∃ B E, (internalStep p).rule B E = A) ∧
      (∀ n, AtStep ys p (history ys p n))

theorem eight_internal : InternalTest BoolTest.Eight.Q := by
  open BoolTest.Eight in
    exact ⟨law,turn,sites,D,passes,extends_joint passes,indicator_inside,
      inside,rfl,rfl,fun _ _ => rfl,exact_internal (extends_joint passes) mass_inside,
      domain_returned (extends_joint passes) mass_inside,
      internal_onto (extends_joint passes) mass_inside,fun n => (internal_history n).1⟩

theorem internal_counterexample :
    ∃ (Y : Type) (R : Y → Y → Prop) (e f i : Y), InternalTest R ∧
      e ≠ f ∧ e ≠ i ∧ f ≠ i ∧ LeanPencils R e f ∧ Box R ∧ ¬ Second R e f i ∧
      ∀ a b c, ¬ LocalBook.Pressure R a b c := by
  open BoolTest.Eight in
    exact ⟨Pt,Q,e,f,i,eight_internal,marks.1,marks.2.1,marks.2.2,grid,box,
      fails_second,no_pressure⟩

theorem not_derivable_internally :
    ¬ (∀ (Y : Type) (R : Y → Y → Prop), InternalTest R → ∃ e f i, LocalBook.Pressure R e f i) := by
  intro h
  obtain ⟨e,f,i,p⟩ := h _ _ eight_internal
  exact BoolTest.Eight.no_pressure e f i p

#print axioms alone_iff
#print axioms alone_misses_mass
#print axioms eight_internal
#print axioms internal_counterexample
#print axioms not_derivable_internally
end Joint
end Concise.NativeIncidenceDiagram.SymmetryTest
